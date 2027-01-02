package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strconv"
	"strings"
	"time"
)

type engine struct {
	name string // 表示名
	cmd  string
	dvi  bool // dvipdfmx が必要
	bib  string
	idx  string
}

var engines = map[string]*engine{
	"pdflatex": {"pdfLaTeX", "pdflatex", false, "bibtex", "makeindex"},
	"lualatex": {"LuaLaTeX", "lualatex", false, "bibtex", "upmendex"},
	"xelatex":  {"XeLaTeX", "xelatex", false, "bibtex", "upmendex"},
	"uplatex":  {"upLaTeX＋dvipdfmx", "uplatex", true, "upbibtex", "upmendex"},
}

type texError struct {
	File string `json:"file"`
	Line int    `json:"line"`
	Msg  string `json:"msg"`
	Ja   string `json:"ja"`
	Main bool   `json:"main"`
}

type compileResult struct {
	OK      bool       `json:"ok"`
	Stopped bool       `json:"stopped"`
	Engine  string     `json:"engine"`
	Passes  int        `json:"passes"`
	Millis  int64      `json:"ms"`
	Errors  []texError `json:"errors"`
	HasPDF  bool       `json:"hasPdf"` // 失敗したが PDF 自体は出力された
	Gen     string     `json:"gen"`
}

type previewMeta struct {
	Gen     string            `json:"gen"`
	TexHash string            `json:"texHash"`
	Engine  string            `json:"engine"`
	Time    string            `json:"time"`
	Hashes  map[string]string `json:"hashes,omitempty"` // 組版した時点の各原稿
	Fresh   bool              `json:"fresh,omitempty"`  // 今の原稿から作ったものか（応答のときだけ入れる）
}

const (
	maxPasses = 6
	jobStamp  = "ktw-last.json"
	jaMapFile = "ktw-ja.map"
)

// jaFontMap は pTeX・upTeX の標準和文フォントを原ノ味フォントに対応づける（ptex-fontmaps の haranoaji と同じ内容）。
const jaFontMap = `rml H HaranoAjiMincho-Regular.otf
rmlv V HaranoAjiMincho-Regular.otf
gbm H HaranoAjiGothic-Medium.otf
gbmv V HaranoAjiGothic-Medium.otf
urml UniJIS-UTF16-H HaranoAjiMincho-Regular.otf
urmlv UniJIS-UTF16-V HaranoAjiMincho-Regular.otf
ugbm UniJIS-UTF16-H HaranoAjiGothic-Medium.otf
ugbmv UniJIS-UTF16-V HaranoAjiGothic-Medium.otf
uprml-h UniJIS-UTF16-H HaranoAjiMincho-Regular.otf
uprml-v UniJIS-UTF16-V HaranoAjiMincho-Regular.otf
upgbm-h UniJIS-UTF16-H HaranoAjiGothic-Medium.otf
upgbm-v UniJIS-UTF16-V HaranoAjiGothic-Medium.otf
uprml-hq UniJIS-UCS2-H HaranoAjiMincho-Regular.otf
upgbm-hq UniJIS-UCS2-H HaranoAjiGothic-Medium.otf
`

func (w *Work) jobname() string {
	return strings.TrimSuffix(path.Base(w.Tex), path.Ext(w.Tex))
}

func (w *Work) buildPath(p ...string) string {
	return filepath.Join(append([]string{w.Dir(), buildDir}, p...)...)
}

// prepareBuild は組版用フォルダーを用意する。\include{sub/x} 用に下位フォルダーも作る。
func (w *Work) prepareBuild(eng string) error {
	r, err := w.root()
	if err != nil {
		return err
	}
	defer r.Close()
	if fi, err := r.Lstat(buildDir); err == nil && !fi.IsDir() {
		return fail("unsafe", "組版用フォルダーがリンクになっているため中止しました。")
	}
	// エンジンを替えたときは、前のエンジンの補助ファイルを使わない
	if b, err := r.ReadFile(buildDir + "/ktw-engine"); err == nil && string(b) != eng {
		r.RemoveAll(buildDir)
	}
	if err := r.MkdirAll(buildDir, 0o755); err != nil {
		return err
	}
	for _, f := range w.projectFiles() {
		if d := path.Dir(f); d != "." && strings.HasSuffix(f, ".tex") {
			r.MkdirAll(buildDir+"/"+d, 0o755)
		}
	}
	return r.WriteFile(buildDir+"/ktw-engine", []byte(eng), 0o644)
}

// auxFiles は次回の組版に読み込まれる補助ファイル（.aux .toc .bbl など）の内容。
func (w *Work) auxFiles() map[string][]byte {
	m := map[string][]byte{}
	filepath.WalkDir(w.buildPath(), func(p string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() || strings.HasPrefix(d.Name(), "ktw-") {
			return nil
		}
		switch strings.ToLower(filepath.Ext(p)) {
		case ".log", ".pdf", ".gz", ".dvi", ".xdv", ".blg", ".ilg", ".bcf", ".xml", ".synctex", ".gz(busy)", ".fls":
			return nil
		}
		if b, err := os.ReadFile(p); err == nil {
			m[p] = b
		}
		return nil
	})
	return m
}

// restoreAux は、失敗・中断した組版が残した補助ファイルを捨て、直前の正常な状態へ戻す。
func (w *Work) restoreAux(old map[string][]byte) {
	for p := range w.auxFiles() {
		if _, ok := old[p]; !ok {
			os.Remove(p)
		}
	}
	for p, b := range old {
		os.WriteFile(p, b, 0o644)
	}
}

// auxState は「もう一度組版が必要か」を判断するための要約。
func (w *Work) auxState() string {
	var parts []string
	for p, b := range w.auxFiles() {
		parts = append(parts, p+"\x00"+hashOf(b))
	}
	sort.Strings(parts)
	return hashOf([]byte(strings.Join(parts, "\n")))
}

var (
	reRerun  = regexp.MustCompile(`(?i)Rerun to get|Rerun LaTeX|\(re\)run LaTeX|Please rerun`)
	reErrFL  = regexp.MustCompile(`^(.+?):(\d+): (.*)$`)
	reAuxErr = regexp.MustCompile(`\\@writefile|\\newlabel|\\@newl@bel|\\contentsline|\\bibcite`)
	reLNum   = regexp.MustCompile(`^l\.(\d+) ?(.*)$`)
)

func (w *Work) compile(ctx context.Context, engID string, progress func(string)) (*compileResult, error) {
	eng := engines[engID]
	if eng == nil {
		return nil, fail("badargs", "組版エンジンの指定が正しくありません。")
	}
	unlock, err := w.lock("build", 200*time.Millisecond)
	if err != nil {
		return nil, fail("busy", "この作品は別のタブで組版中です。")
	}
	defer unlock()
	tb := findTeX(w.conf)
	bin := tb.find(eng.cmd)
	if bin == "" {
		return nil, &AppError{Code: "notex", Msg: eng.name + "（" + eng.cmd + "）が見つかりません。TeX Live または MiKTeX をインストールしてください。", Detail: "https://www.tug.org/texlive/\n「ヘルプ → 動作環境の確認」で検出状況を確認できます。"}
	}
	_, texHash, err := w.readTex()
	if err != nil {
		return nil, err
	}
	hashes := w.inputHashes()
	res := &compileResult{Engine: engID, Errors: []texError{}}
	start := time.Now()
	var saved map[string][]byte
	for try := 0; ; try++ {
		if err := w.prepareBuild(engID); err != nil {
			return nil, err
		}
		saved = w.auxFiles()
		var broken bool
		broken, err = w.passes(ctx, tb, eng, bin, res, progress)
		// 前回の中断などで補助ファイルが壊れていたら、消して一度だけやり直す
		if err == nil && broken && try == 0 && ctx.Err() == nil {
			w.removeBuild()
			res.Errors, res.OK = []texError{}, false
			continue
		}
		break
	}
	res.Millis = time.Since(start).Milliseconds()
	if !res.OK {
		w.restoreAux(saved)
	}
	if ctx.Err() != nil {
		return &compileResult{Engine: engID, Stopped: true, Millis: res.Millis, Errors: []texError{}}, nil
	}
	if err != nil {
		return nil, err
	}
	meta := previewMeta{Gen: time.Now().Format("20060102150405") + "-" + randHex()[:6], TexHash: texHash, Hashes: hashes, Engine: engID, Time: time.Now().Format("2006-01-02 15:04:05")}
	if !res.OK {
		res.HasPDF = w.hasPDF()
		b, _ := json.Marshal(meta)
		os.WriteFile(w.buildPath(jobStamp), b, 0o644)
		return res, nil
	}
	if err := w.publish(meta); err != nil {
		return nil, err
	}
	res.Gen = meta.Gen
	return res, nil
}

// passes は必要な回数だけ組版する。broken は補助ファイル由来のエラーを示す。
func (w *Work) passes(ctx context.Context, tb *texTools, eng *engine, bin string, res *compileResult, progress func(string)) (broken bool, err error) {
	job := w.jobname()
	args := []string{"-synctex=1", "-interaction=nonstopmode", "-file-line-error", "-no-shell-escape", "-output-directory=" + buildDir, "-jobname=" + job, w.Tex}
	miktex, began := isMiKTeX(bin), time.Now()
	if miktex {
		// 足りないパッケージだけを、その場で自動導入する。この組版だけの指定で、MiKTeX の設定は変えない。
		// 指定しないと MiKTeX は途中で確認画面を出そうとし、補助プログラムからでは異常終了することがある
		args = append([]string{"--enable-installer"}, args...)
		if eng.cmd == "uplatex" {
			// MiKTeX の upLaTeX（e-upTeX）には -synctex がなく、付けると "unknown option" で起動しない
			args = slices.DeleteFunc(args, func(a string) bool { return strings.HasPrefix(a, "-synctex") })
		}
	}
	os.Remove(w.buildPath(job + ".pdf"))
	before := w.auxState()
	for res.Passes = 1; ; res.Passes++ {
		label := fmt.Sprintf("%s で組版中（%d回目）", eng.name, res.Passes)
		progress(label)
		stopNote := func() bool { return true }
		if miktex {
			stopNote = time.AfterFunc(15*time.Second, func() {
				progress(label + "　足りないパッケージを導入していることがあります。そのままお待ちください")
			}).Stop
		}
		out, code, err := w.run(ctx, tb, w.Dir(), nil, bin, args...)
		stopNote()
		if ctx.Err() != nil {
			return false, nil
		}
		if err != nil {
			return false, &AppError{Code: "notex", Msg: eng.name + " を起動できませんでした。", Detail: err.Error()}
		}
		log := w.readLog()
		if code != 0 {
			res.Errors, broken = w.parseErrors(log)
			if len(res.Errors) == 0 {
				msg := tail(out, 600)
				if miktex {
					if f := miktexFatal(eng.cmd, began); f != "" {
						msg += "\nMiKTeX の記録:\n" + f
					}
				}
				res.Errors = []texError{{Msg: msg, Ja: "組版が異常終了しました。ログを確認してください。"}}
			}
			return broken, nil
		}
		again := w.bibliography(ctx, tb, eng, progress)
		again = w.index(ctx, tb, eng, progress) || again
		after := w.auxState()
		if (after == before && !again && !(reRerun.MatchString(log) && res.Passes == 1)) || res.Passes >= maxPasses {
			break
		}
		before = after
	}
	if eng.dvi {
		dp := tb.find("dvipdfmx")
		if dp == "" {
			return false, fail("notex", "dvipdfmx が見つかりません。")
		}
		progress("dvipdfmx で PDF に変換中")
		dargs := []string{"-o", buildDir + "/" + job + ".pdf", buildDir + "/" + job + ".dvi"}
		if isMiKTeX(dp) {
			// 組版と同じ理由。TeX エンジン以外では、この名前の指定になる
			dargs = append([]string{"--miktex-enable-installer"}, dargs...)
			// MiKTeX には日本語フォントの対応表が用意されていないことがあり、そのままでは
			// "Could not locate ... uprml-h" で止まる。設定は変えず、この変換だけに対応表を渡す
			if err := os.WriteFile(w.buildPath(jaMapFile), []byte(jaFontMap), 0o644); err != nil {
				return false, err
			}
			dargs = append(dargs[:1:1], append([]string{"-f", "./" + buildDir + "/" + jaMapFile}, dargs[1:]...)...)
		}
		out, code, err := w.run(ctx, tb, w.Dir(), nil, dp, dargs...)
		if ctx.Err() != nil {
			return false, nil
		}
		if err != nil || code != 0 {
			res.Errors = []texError{{Msg: tail(out, 600), Ja: "dvipdfmx での PDF 変換に失敗しました。"}}
			return false, nil
		}
	}
	if !w.hasPDF() {
		res.Errors = []texError{{Msg: "No pages of output.", Ja: "PDF が出力されませんでした（本文が空の可能性があります）。"}}
		return false, nil
	}
	res.OK = true
	return false, nil
}

func (w *Work) hasPDF() bool {
	fi, err := os.Stat(w.buildPath(w.jobname() + ".pdf"))
	return err == nil && fi.Size() > 0
}

// stamp は入力が前回から変わったときだけ true を返し、記録を更新する。
func (w *Work) stamp(name, key string) bool {
	f := w.buildPath("ktw-" + name)
	if b, err := os.ReadFile(f); err == nil && string(b) == key {
		return false
	}
	os.WriteFile(f, []byte(key), 0o644)
	return true
}

func (w *Work) bibliography(ctx context.Context, tb *texTools, eng *engine, progress func(string)) bool {
	job := w.jobname()
	var key bytes.Buffer
	tool, args, dir := "", []string{job}, w.buildPath()
	if b, err := os.ReadFile(w.buildPath(job + ".bcf")); err == nil {
		tool = "biber"
		args, dir = []string{buildDir + "/" + job}, w.Dir()
		key.Write(b)
	} else {
		found := false
		filepath.WalkDir(w.buildPath(), func(p string, d fs.DirEntry, err error) error {
			if err != nil || filepath.Ext(p) != ".aux" {
				return nil
			}
			b, _ := os.ReadFile(p)
			for _, l := range strings.Split(string(b), "\n") {
				if strings.HasPrefix(l, `\bibdata`) {
					found = true
				}
				if strings.HasPrefix(l, `\citation`) || strings.HasPrefix(l, `\bib`) {
					key.WriteString(l + "\n")
				}
			}
			return nil
		})
		if !found {
			return false
		}
		tool = eng.bib
	}
	for _, f := range w.projectFiles() {
		if e := path.Ext(f); e == ".bib" || e == ".bst" {
			b, _ := os.ReadFile(filepath.Join(w.Dir(), filepath.FromSlash(f)))
			key.WriteString(f + hashOf(b))
		}
	}
	if !w.stamp("bib", hashOf(key.Bytes())) {
		return false
	}
	bin := tb.find(tool)
	if bin == "" {
		return false
	}
	progress(tool + " で文献処理中")
	// 組版用フォルダーの中で動かすため、原稿側のフォルダーも検索対象にする
	sep := string(os.PathListSeparator)
	w.run(ctx, tb, dir, []string{"BIBINPUTS=.." + sep, "BSTINPUTS=.." + sep}, bin, args...)
	return true
}

func (w *Work) index(ctx context.Context, tb *texTools, eng *engine, progress func(string)) bool {
	job := w.jobname()
	b, err := os.ReadFile(w.buildPath(job + ".idx"))
	if err != nil || len(b) == 0 || !w.stamp("idx", hashOf(b)) {
		return false
	}
	bin := tb.find(eng.idx)
	if bin == "" {
		bin = tb.find("makeindex")
	}
	if bin == "" {
		return false
	}
	progress("索引を作成中")
	w.run(ctx, tb, w.buildPath(), nil, bin, job+".idx")
	return true
}

type limited struct{ b []byte }

func (l *limited) Write(p []byte) (int, error) {
	l.b = append(l.b, p...)
	if len(l.b) > 1<<20 {
		l.b = append([]byte(nil), l.b[len(l.b)-(1<<19):]...)
	}
	return len(p), nil
}

// run はシェルを介さず、実行ファイルを直接起動する。
func (w *Work) run(ctx context.Context, tb *texTools, dir string, env []string, bin string, args ...string) (string, int, error) {
	cmd := exec.CommandContext(ctx, bin, args...)
	cmd.Dir = dir
	cmd.Env = append(os.Environ(),
		"PATH="+filepath.Dir(bin)+string(os.PathListSeparator)+os.Getenv("PATH"),
		"max_print_line=1000", "error_line=254", "half_error_line=238",
		"command_line_encoding=utf-8")
	cmd.Env = append(cmd.Env, env...)
	hideWindow(cmd)
	cmd.Cancel = func() error { return killTree(cmd) }
	cmd.WaitDelay = 3 * time.Second
	var out limited
	cmd.Stdout, cmd.Stderr = &out, &out
	err := cmd.Run()
	var ee *exec.ExitError
	if errors.As(err, &ee) {
		return string(out.b), ee.ExitCode(), nil
	}
	return string(out.b), 0, err
}

func tail(s string, n int) string {
	s = strings.ToValidUTF8(strings.TrimSpace(s), "?")
	if len(s) > n {
		s = strings.ToValidUTF8(s[len(s)-n:], "")
	}
	return s
}

func (w *Work) readLog() string {
	b, err := os.ReadFile(w.buildPath(w.jobname() + ".log"))
	if err != nil {
		return ""
	}
	return strings.ReplaceAll(strings.ToValidUTF8(string(b), "?"), "\r\n", "\n")
}

func (w *Work) parseErrors(log string) (errs []texError, auxBroken bool) {
	lines := strings.Split(log, "\n")
	seen := map[string]bool{}
	for i, l := range lines {
		var e texError
		if m := reErrFL.FindStringSubmatch(l); m != nil && !strings.HasPrefix(l, "l.") && (strings.Contains(m[1], ".") && !strings.ContainsAny(m[1], "()[]{}")) {
			e.File, e.Msg = strings.TrimPrefix(filepath.ToSlash(m[1]), "./"), strings.TrimSpace(m[3])
			e.Line, _ = strconv.Atoi(m[2])
		} else if strings.HasPrefix(l, "! ") {
			e.Msg = strings.TrimSpace(l[2:])
			for _, k := range lines[i+1 : min(i+12, len(lines))] {
				if m := reLNum.FindStringSubmatch(k); m != nil {
					e.Line, _ = strconv.Atoi(m[1])
					e.File = w.Tex
					break
				}
			}
		} else {
			continue
		}
		if e.Msg == "" || strings.HasPrefix(e.Msg, "==>") {
			continue
		}
		if strings.HasPrefix(e.Msg, "Undefined control sequence") {
			for _, k := range lines[i+1 : min(i+12, len(lines))] {
				if m := reLNum.FindStringSubmatch(k); m != nil {
					if j := strings.LastIndex(m[2], `\`); j >= 0 {
						e.Msg = "Undefined control sequence " + strings.TrimSpace(m[2][j:])
					}
					break
				}
			}
		}
		e.Main = e.File == w.Tex
		// 組版用フォルダー内（.aux/.toc 等）でのエラーは、補助ファイルの破損とみなす
		if strings.HasPrefix(e.File, buildDir+"/") || strings.Contains(e.File, "/"+buildDir+"/") || reAuxErr.MatchString(e.Msg) {
			auxBroken = true
		}
		e.Ja = explain(e.Msg)
		k := fmt.Sprint(e.File, e.Line, e.Msg)
		if !seen[k] && len(errs) < 50 {
			seen[k] = true
			errs = append(errs, e)
		}
	}
	return
}

var explainTable = []struct{ re, ja string }{
	{`^Undefined control sequence (.*)`, "定義されていない命令です: $1"},
	{`^Undefined control sequence`, "定義されていない命令があります"},
	{"File [`'](c70ip[^']*)' not found", "日本語フォント定義 $1 がありません（TeX Live の collection-langjapanese / ipaex-type1 を導入してください）"},
	{"File [`']([^']*\\.(?:sty|cls))' not found", "パッケージ $1 がインストールされていません（TeX Live なら tlmgr、MiKTeX なら MiKTeX Console で追加できます）"},
	{"File [`']([^']*)' not found", "ファイル $1 が見つかりません"},
	{`Font .* not (?:loadable|found)|cannot be found.*font`, "フォントが見つかりません"},
	{`^Missing \$ inserted`, "数式の $ が足りません（数式外で数式用の記号を使った可能性があります）"},
	{`^Missing (.) inserted`, "$1 が足りません"},
	{`^Missing number`, "数値が必要な場所に数値がありません"},
	{`^Extra \}, or forgotten`, "} が余っているか、対応する記号を忘れています"},
	{`^Too many \}'s`, "} が多すぎます"},
	{`^Runaway argument|^Paragraph ended before (.*) was complete`, "引数の } の閉じ忘れの可能性があります"},
	{`^File ended while scanning`, "ファイルの終わりまで } や \\end が見つかりません（閉じ忘れ）"},
	{`begin\{(.*?)\}.*ended by .*end\{(.*?)\}`, "\\begin{$1} が \\end{$2} で閉じられています"},
	{`^LaTeX Error: Environment (\S+) undefined`, "環境 $1 は定義されていません"},
	{`^LaTeX Error: Missing .begin.document`, "\\begin{document} の前に本文があります"},
	{`(?:Unicode|Invalid UTF-8).*`, "このエンジンでは扱えない文字があります（日本語が CJK 環境の外にある可能性があります）"},
	{`^Emergency stop`, "組版を続けられず停止しました"},
	{`^Misplaced alignment tab`, "& の位置が正しくありません（文字の & は \\& と書きます）"},
	{`^Extra alignment tab`, "表の列数が多すぎます"},
	{`^Double (super|sub)script`, "上付き・下付き文字が二重です（{ } でまとめてください）"},
	{`^TeX capacity exceeded`, "TeX の処理容量を超えました（命令の無限ループの可能性があります）"},
	{`^LaTeX Error: Unknown graphics extension|Cannot determine size of graphic|Unable to load picture`, "この形式の図版を読み込めません"},
	{`fontspec Error|The font .* cannot be found`, "指定されたフォントがこのPCにありません"},
	{`^Illegal parameter number`, "# の使い方が正しくありません"},
	{`^You can't use`, "この場所では使えない命令です"},
}

var explainRE []*regexp.Regexp

func explain(msg string) string {
	if explainRE == nil {
		for _, e := range explainTable {
			explainRE = append(explainRE, regexp.MustCompile(e.re))
		}
	}
	for i, re := range explainRE {
		if m := re.FindStringSubmatchIndex(msg); m != nil {
			return string(re.ExpandString(nil, strings.ReplaceAll(strings.ReplaceAll(explainTable[i].ja, "$ ", "$$ "), "$1", "${1}"), msg, m))
		}
	}
	return ""
}

// ---- プレビュー（最後に正常生成された PDF と SyncTeX の組） ----

func (w *Work) previewFile(gen, ext string) string {
	return filepath.Join(w.dataDir("preview"), filepath.Base(gen)+ext)
}

func (w *Work) previewMeta() *previewMeta {
	b, err := os.ReadFile(filepath.Join(w.dataDir("preview"), "current.json"))
	if err != nil {
		return nil
	}
	var m previewMeta
	if json.Unmarshal(b, &m) != nil || m.Gen == "" {
		return nil
	}
	return &m
}

func (w *Work) publish(m previewMeta) error {
	dir := w.dataDir("preview")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	for _, ext := range []string{".synctex.gz", ".pdf"} {
		b, err := os.ReadFile(w.buildPath(w.jobname() + ext))
		if err != nil {
			if ext == ".pdf" {
				return &AppError{Code: "io", Msg: "生成されたPDFを読み込めません。", Detail: err.Error()}
			}
			continue
		}
		if err := writeFile(w.previewFile(m.Gen, ext), b); err != nil {
			return &AppError{Code: "io", Msg: "プレビュー用PDFを書き込めません。", Detail: err.Error()}
		}
	}
	b, _ := json.Marshal(m)
	if err := writeFile(filepath.Join(dir, "current.json"), b); err != nil {
		return err
	}
	list, _ := os.ReadDir(dir) // 旧世代を片付ける（使用中なら次回）
	for _, e := range list {
		if e.Name() != "current.json" && !strings.HasPrefix(e.Name(), m.Gen) {
			os.Remove(filepath.Join(dir, e.Name()))
		}
	}
	return nil
}

func (w *Work) publishFailed() error {
	b, err := os.ReadFile(w.buildPath(jobStamp))
	var m previewMeta
	if err != nil || json.Unmarshal(b, &m) != nil || !w.hasPDF() {
		return fail("nopdf", "表示できるPDFがありません。")
	}
	return w.publish(m)
}

func (w *Work) removeBuild() {
	if r, err := w.root(); err == nil {
		retry(func() error { return r.RemoveAll(buildDir) })
		r.Close()
	}
}

func (w *Work) clean() error {
	unlock, err := w.lock("build", 200*time.Millisecond)
	if err != nil {
		return err
	}
	defer unlock()
	w.removeBuild()
	return nil
}
