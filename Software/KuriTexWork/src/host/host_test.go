package main

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"math"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"testing"
	"time"
)

var bg = context.Background()

func quiet(string) {}

func must(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		if a, ok := err.(*AppError); ok {
			t.Fatalf("%s: %s\n%s", a.Code, a.Msg, a.Detail)
		}
		t.Fatal(err)
	}
}

func code(err error) string {
	if a, ok := err.(*AppError); ok {
		return a.Code
	}
	return fmt.Sprint(err)
}

func sh(t *testing.T, dir string, args ...string) string {
	t.Helper()
	c := exec.Command(args[0], args[1:]...)
	c.Dir = dir
	b, err := c.CombinedOutput()
	if err != nil {
		t.Fatalf("%v: %v\n%s", args, err, b)
	}
	return strings.TrimSpace(string(b))
}

const testDir = "Translations/01_kanazawa-formal-grammar"

type fixture struct {
	t      *testing.T
	home   *Home
	w      *Work
	remote string // bare
	other  string // 別PCに見立てた clone
}

func put(t *testing.T, p, s string) {
	t.Helper()
	must(t, os.MkdirAll(filepath.Dir(p), 0o755))
	must(t, os.WriteFile(p, []byte(s), 0o644))
}

var body = func() string {
	var b strings.Builder
	b.WriteString("\\documentclass{article}\n\\begin{document}\n")
	for i := 1; i <= 60; i++ {
		fmt.Fprintf(&b, "Paragraph %d 本文%d。\n\n", i, i)
	}
	return b.String() + "\\end{document}\n"
}()

// newFixture は、空白と日本語を含むパスの下に GitHub の代役（ローカルの bare リポジトリ）を作る。
func newFixture(t *testing.T) *fixture {
	base := filepath.Join(t.TempDir(), "栗山 貴之 のPC")
	f := &fixture{t: t, home: &Home{filepath.Join(base, "KuriTexWork")}, remote: filepath.Join(base, "gh", "o", "r.git"), other: filepath.Join(base, "other")}
	must(t, os.MkdirAll(filepath.Dir(f.remote), 0o755))
	cfg := filepath.Join(base, "gitconfig")
	put(t, cfg, fmt.Sprintf("[user]\n name=Test\n email=t@example.com\n[init]\n defaultBranch=main\n[url \"file://%s/\"]\n insteadOf=https://github.com/\n", filepath.ToSlash(filepath.Join(base, "gh"))))
	t.Setenv("GIT_CONFIG_GLOBAL", cfg)
	t.Setenv("GIT_CONFIG_NOSYSTEM", "1")
	sh(t, base, "git", "init", "-q", "--bare", f.remote)
	sh(t, f.remote, "git", "config", "uploadpack.allowFilter", "true")
	sh(t, f.remote, "git", "config", "uploadpack.allowAnySHA1InWant", "true")
	sh(t, base, "git", "clone", "-q", f.remote, f.other)
	put(t, filepath.Join(f.other, testDir, "main.tex"), body)
	put(t, filepath.Join(f.other, testDir, "main.pdf"), "%PDF-remote\x00")
	put(t, filepath.Join(f.other, testDir, "lecture1_figures_exact", "a.png"), "\x89PNG\x00\x01\x02")
	put(t, filepath.Join(f.other, "Private", "secret.txt"), "個人情報 TOP-SECRET")
	put(t, filepath.Join(f.other, ".github/workflows/kanazawa.yml"), "name: x\n")
	sh(t, f.other, "git", "add", "-A")
	sh(t, f.other, "git", "commit", "-qm", "init")
	sh(t, f.other, "git", "push", "-q", "origin", "HEAD:main")
	c, _ := json.Marshal(map[string]any{"contents": []Content{{ID: "kanazawa", Title: "金澤文法", Repository: "o/r", Branch: "main", Directory: testDir, Tex: "main.tex", Pdf: "main.pdf", Engine: "pdflatex"}}})
	put(t, f.home.path("config", "contents.json"), string(c))
	w, err := f.home.work("kanazawa")
	must(t, err)
	f.w = w
	return f
}

func (f *fixture) otherPush(change func()) {
	f.t.Helper()
	sh(f.t, f.other, "git", "pull", "-q", "origin", "main")
	change()
	sh(f.t, f.other, "git", "add", "-A")
	sh(f.t, f.other, "git", "commit", "-qm", "other")
	sh(f.t, f.other, "git", "push", "-q", "origin", "HEAD:main")
}
func (f *fixture) edit(old, new string) {
	f.t.Helper()
	text, h, err := f.w.readTex()
	must(f.t, err)
	if !strings.Contains(text, old) {
		f.t.Fatalf("missing %q", old)
	}
	_, err = f.w.saveTex(strings.Replace(text, old, new, 1), h, false)
	must(f.t, err)
}
func (f *fixture) show(p string) string {
	f.t.Helper()
	c := exec.Command("git", "-C", f.remote, "show", "main:"+p)
	b, err := c.Output()
	if err != nil {
		return "<none>"
	}
	return string(b)
}
func (f *fixture) otherEdit(old, new string) {
	f.otherPush(func() {
		p := filepath.Join(f.other, testDir, "main.tex")
		b, _ := os.ReadFile(p)
		put(f.t, p, strings.Replace(string(b), old, new, 1))
	})
}

func TestInitialFetchOnlyTarget(t *testing.T) {
	f := newFixture(t)
	must(t, f.w.fetchInitial(bg, quiet))
	text, _, err := f.w.readTex()
	must(t, err)
	if text != body {
		t.Fatal("tex differs")
	}
	if _, err := os.Stat(filepath.Join(f.w.Dir(), "lecture1_figures_exact", "a.png")); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(filepath.Join(f.w.Dir(), "main.pdf")); err == nil {
		t.Fatal("main.pdf は取得しないはず")
	}
	// 他の資料の中身がローカルに無いこと
	secret := blobSHA([]byte("個人情報 TOP-SECRET"))
	out := sh(t, f.w.repoDir(), "git", "cat-file", "--batch-all-objects", "--batch-check")
	if strings.Contains(out, secret) {
		t.Fatal("対象外の資料が取得されている")
	}
	if !strings.Contains(out, blobSHA([]byte(body))) {
		t.Fatal("一覧の検査が機能していない")
	}
}

func TestUpdatePushOnlyTarget(t *testing.T) {
	f := newFixture(t)
	must(t, f.w.fetchInitial(bg, quiet))
	r, err := f.w.update(bg, quiet)
	must(t, err)
	if r.Status != "uptodate" {
		t.Fatal(r.Status)
	}
	f.edit("Paragraph 3 ", "段落３ ")
	for _, n := range []string{"main.pdf", "main.aux", "main.synctex.gz", "memo.exe", "_ktwbuild/main.pdf"} {
		put(t, filepath.Join(f.w.Dir(), filepath.FromSlash(n)), "junk")
	}
	put(t, filepath.Join(f.w.Dir(), "fig 新.png"), "new\x00fig")
	head := sh(t, f.remote, "git", "rev-parse", "main")
	r, err = f.w.update(bg, quiet)
	must(t, err)
	if r.Status != "pushed" {
		t.Fatalf("%+v", r)
	}
	if sh(t, f.remote, "git", "rev-parse", "main^") != head {
		t.Fatal("直前のコミットに積まれていない")
	}
	got := sh(t, f.remote, "git", "-c", "core.quotePath=false", "diff", "--name-only", "main^", "main")
	if got != testDir+"/fig 新.png\n"+testDir+"/main.tex" {
		t.Fatalf("変更ファイル: %s", got)
	}
	if !strings.Contains(f.show(testDir+"/main.tex"), "段落３ ") || f.show(".github/workflows/kanazawa.yml") != "name: x\n" || f.show(testDir+"/main.pdf") != "%PDF-remote\x00" {
		t.Fatal("リモートの内容が想定と異なる")
	}
	r, err = f.w.update(bg, quiet)
	must(t, err)
	if r.Status != "uptodate" {
		t.Fatalf("%+v", r)
	}
}

func TestUpdatePullAndMerge(t *testing.T) {
	f := newFixture(t)
	must(t, f.w.fetchInitial(bg, quiet))
	// Actions による PDF 更新だけなら何も起きない
	f.otherPush(func() { put(t, filepath.Join(f.other, testDir, "main.pdf"), "%PDF-actions\x00") })
	r, err := f.w.update(bg, quiet)
	must(t, err)
	if r.Status != "uptodate" {
		t.Fatalf("%+v", r)
	}
	f.otherEdit("Paragraph 5 ", "REMOTE5 ")
	r, err = f.w.update(bg, quiet)
	must(t, err)
	text, _, _ := f.w.readTex()
	if r.Status != "pulled" || !r.TexChanged || !strings.Contains(text, "REMOTE5") {
		t.Fatalf("%+v", r)
	}
	// 離れた箇所の双方変更 → 両方残る
	f.otherEdit("Paragraph 10 ", "REMOTE10 ")
	f.edit("Paragraph 50 ", "LOCAL50 ")
	r, err = f.w.update(bg, quiet)
	must(t, err)
	text, _, _ = f.w.readTex()
	if r.Status != "merged" || !strings.Contains(text, "REMOTE10") || !strings.Contains(text, "LOCAL50") || f.show(testDir+"/main.tex") != text {
		t.Fatalf("%+v", r)
	}
	// リモートでのファイル追加・削除
	f.otherPush(func() {
		put(t, filepath.Join(f.other, testDir, "new", "b.png"), "b\x00")
		os.Remove(filepath.Join(f.other, testDir, "lecture1_figures_exact", "a.png"))
	})
	_, err = f.w.update(bg, quiet)
	must(t, err)
	if _, err := os.Stat(filepath.Join(f.w.Dir(), "new", "b.png")); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(filepath.Join(f.w.Dir(), "lecture1_figures_exact", "a.png")); err == nil {
		t.Fatal("削除が反映されない")
	}
	// ローカルでの誤削除は GitHub に波及せず、復元される
	os.Remove(filepath.Join(f.w.Dir(), "new", "b.png"))
	r, err = f.w.update(bg, quiet)
	must(t, err)
	if _, err := os.Stat(filepath.Join(f.w.Dir(), "new", "b.png")); err != nil || len(r.Pushed) != 0 {
		t.Fatalf("復元されない %+v", r)
	}
}

func conflictSetup(t *testing.T) *fixture {
	f := newFixture(t)
	must(t, f.w.fetchInitial(bg, quiet))
	f.otherEdit("Paragraph 7 ", "GITHUB7 ")
	f.otherEdit("Paragraph 40 ", "GITHUB40 ")
	f.edit("Paragraph 7 ", "PC7 ")
	head := sh(t, f.remote, "git", "rev-parse", "main")
	before, _, _ := f.w.readTex()
	r, err := f.w.update(bg, quiet)
	must(t, err)
	after, _, _ := f.w.readTex()
	if r.Status != "conflict" || len(r.Conflicts) != 1 || !r.Conflicts[0].Text {
		t.Fatalf("%+v", r)
	}
	if before != after || sh(t, f.remote, "git", "rev-parse", "main") != head {
		t.Fatal("競合時に原稿かGitHubが変更された")
	}
	m, _ := filepath.Glob(filepath.Join(f.w.dataDir("conflicts"), "*", "*", "main.tex"))
	if len(m) != 3 {
		t.Fatalf("双方の控えが無い: %v", m)
	}
	return f
}

func TestConflictBoth(t *testing.T) {
	f := conflictSetup(t)
	must(t, f.w.resolve(bg, "both"))
	text, _, _ := f.w.readTex()
	if !strings.Contains(text, "PC7") || !strings.Contains(text, "GITHUB7") || !strings.Contains(text, "GITHUB40") {
		t.Fatal("両方の内容が入っていない")
	}
	if _, err := f.w.update(bg, quiet); code(err) != "markers" {
		t.Fatal(err)
	}
	text = regexp.MustCompile(`(?s)<<<<<<< .*?>>>>>>> [^\n]*\n`).ReplaceAllString(text, "PC7 と GITHUB7\n")
	_, h, _ := f.w.readTex()
	_, err := f.w.saveTex(text, h, false)
	must(t, err)
	r, err := f.w.update(bg, quiet)
	must(t, err)
	if r.Status != "pushed" || f.show(testDir+"/main.tex") != text {
		t.Fatalf("%+v", r)
	}
}

func TestConflictMineTheirs(t *testing.T) {
	for _, choice := range []string{"mine", "theirs"} {
		f := conflictSetup(t)
		must(t, f.w.resolve(bg, choice))
		r, err := f.w.update(bg, quiet)
		must(t, err)
		text, _, _ := f.w.readTex()
		if f.show(testDir+"/main.tex") != text {
			t.Fatal("不一致")
		}
		if choice == "mine" && (r.Status != "pushed" || !strings.Contains(text, "PC7")) || choice == "theirs" && (r.Status != "uptodate" || !strings.Contains(text, "GITHUB7")) {
			t.Fatalf("%s %+v", choice, r)
		}
	}
}

func TestPushRaceAndOffline(t *testing.T) {
	f := newFixture(t)
	must(t, f.w.fetchInitial(bg, quiet))
	f.edit("Paragraph 3 ", "L3 ")
	n := 0
	r, err := f.w.update(bg, func(s string) {
		if strings.Contains(s, "送信") && n == 0 { // 送信直前に GitHub 側が進む状況
			n++
			f.otherEdit("Paragraph 30 ", "R30 ")
		}
	})
	must(t, err)
	if got := f.show(testDir + "/main.tex"); r.Status != "merged" || !strings.Contains(got, "L3 ") || !strings.Contains(got, "R30 ") {
		t.Fatalf("%+v", r)
	}
	must(t, os.Rename(f.remote, f.remote+".off"))
	f.edit("L3 ", "OFFLINE ")
	if _, err := f.w.update(bg, quiet); err == nil {
		t.Fatal("オフラインで成功扱い")
	}
	if text, _, _ := f.w.readTex(); !strings.Contains(text, "OFFLINE ") {
		t.Fatal("編集が失われた")
	}
}

func TestUpdateWhileSaving(t *testing.T) {
	f := newFixture(t)
	must(t, f.w.fetchInitial(bg, quiet))
	f.otherEdit("Paragraph 10 ", "R10 ")
	f.edit("Paragraph 3 ", "L3 ")
	_, err := f.w.update(bg, func(s string) {
		if strings.Contains(s, "送信") {
			f.edit("Paragraph 50 ", "LATE50 ")
		}
	})
	must(t, err)
	text, _, _ := f.w.readTex()
	for _, x := range []string{"L3 ", "R10 ", "LATE50 "} {
		if !strings.Contains(text, x) {
			t.Fatal("失われた: " + x)
		}
	}
	r, err := f.w.update(bg, quiet)
	must(t, err)
	if r.Status != "pushed" || f.show(testDir+"/main.tex") != text {
		t.Fatalf("%+v", r)
	}
}

func TestSaveProtection(t *testing.T) {
	f := newFixture(t)
	must(t, f.w.fetchInitial(bg, quiet))
	text, h, _ := f.w.readTex()
	put(t, filepath.Join(f.w.Dir(), "main.tex"), text+"% 外部")
	if _, err := f.w.saveTex(text+"% 自分", h, false); code(err) != "changed" {
		t.Fatal(err)
	}
	_, err := f.w.saveTex(text+"% 自分", h, true)
	must(t, err)
	l, _ := os.ReadDir(f.w.dataDir("backups"))
	b, _ := os.ReadFile(filepath.Join(f.w.dataDir("backups"), l[len(l)-1].Name()))
	if string(b) != text+"% 外部" {
		t.Fatal("上書き前の控えが無い")
	}
	must(t, f.w.writeDraft("下書き", h))
	if d := f.w.readDraft(); d == nil || d.Text != "下書き" {
		t.Fatal("draft")
	}
	// UTF-8 でない原稿は開かない
	put(t, filepath.Join(f.w.Dir(), "main.tex"), "\x93\xfa\x96\x7b")
	if _, _, err := f.w.readTex(); code(err) != "encoding" {
		t.Fatal(err)
	}
}

func TestSymlinkEscape(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("リンク作成に管理者権限が必要")
	}
	f := newFixture(t)
	must(t, f.w.fetchInitial(bg, quiet))
	out := filepath.Join(t.TempDir(), "outside.tex")
	put(t, out, "外")
	p := filepath.Join(f.w.Dir(), "main.tex")
	os.Remove(p)
	must(t, os.Symlink(out, p))
	if _, _, err := f.w.readTex(); err == nil {
		t.Fatal("リンク先を読めた")
	}
	if _, err := f.w.saveTex("x", "", true); err == nil {
		t.Fatal("リンク先へ書けた")
	}
	if b, _ := os.ReadFile(out); string(b) != "外" {
		t.Fatal("領域外が変更された")
	}
	// フォルダーがリンクの場合
	r, _ := f.w.root()
	defer r.Close()
	must(t, os.Symlink(filepath.Dir(out), filepath.Join(f.w.Dir(), "ln")))
	if writeIn(r, "ln/evil.tex", []byte("x")) == nil {
		t.Fatal("リンクのフォルダー経由で書けた")
	}
}

func TestConfigValidation(t *testing.T) {
	for _, p := range []string{"../x", "a/../b", "/etc", `a\b`, "C:/x", "a//b", ".git", "a/.github", "con", "a/nul.tex", "", "x.", "a\x01"} {
		if safeRel(p) {
			t.Errorf("通ってしまう: %q", p)
		}
	}
	for _, p := range []string{"Translations/01_kanazawa-formal-grammar", "図/図 1.png", "main.tex"} {
		if !safeRel(p) {
			t.Errorf("拒否される: %q", p)
		}
	}
	h := &Home{t.TempDir()}
	put(t, h.path("config", "contents.json"), "\xef\xbb\xbf"+`{"contents":[{"id":"a","title":"あ","repository":"o/r","directory":"d"},{"id":"a","title":"重複","repository":"o/r","directory":"d"},{"id":"b","title":"悪","repository":"o/r","directory":"../d"}]}`)
	c, err := h.loadConfig()
	must(t, err)
	if len(c.Contents) != 1 || len(c.Problems) != 2 || c.Contents[0].Engine != "pdflatex" || c.Contents[0].Pdf != "main.pdf" {
		t.Fatalf("%+v", c)
	}
	put(t, h.path("config", "contents.json"), "{\n\"contents\":[\n{\"id\":\"a\",}\n]}")
	if _, err := h.loadConfig(); err == nil || !strings.Contains(err.Error(), "3行目") {
		t.Fatal(err)
	}
}

// ---- 組版と SyncTeX（TeX がある環境だけ） ----

const jaBody = "\\documentclass{article}\n\\usepackage[utf8]{inputenc}\n\\usepackage{CJKutf8}\n\\begin{document}\n\\begin{CJK}{UTF8}{ipxm}\n\\tableofcontents\n\\section{文脈自由文法}\n日本語の本文です。数式 $S \\to aSb$ を含みます。\n\n\\section{正規言語}\n次の段落。\\newpage 2ページ目の本文。\n\\end{CJK}\n\\end{document}\n"

func compileWork(t *testing.T, eng, tex string) *Work {
	t.Helper()
	if findTeX(nil).find(engines[eng].cmd) == "" {
		t.Skip("TeX がありません")
	}
	h := &Home{filepath.Join(t.TempDir(), "日本語 パス", "KuriTexWork")}
	put(t, h.path("config", "contents.json"), `{"contents":[{"id":"t","title":"試験","repository":"o/r","directory":"d","engine":"`+eng+`"}]}`)
	put(t, h.path("works", "t", "main.tex"), tex)
	w, err := h.work("t")
	must(t, err)
	return w
}

func TestCompileCycle(t *testing.T) {
	w := compileWork(t, "pdflatex", jaBody)
	r, err := w.compile(bg, "pdflatex", quiet)
	must(t, err)
	if !r.OK || r.Passes < 2 {
		t.Fatalf("%+v", r)
	}
	r, err = w.compile(bg, "pdflatex", quiet)
	must(t, err)
	if !r.OK || r.Passes != 1 {
		t.Fatalf("変更なしは1回で済むはず: %+v", r)
	}
	good := w.previewMeta().Gen
	// 構文エラー → 直前の PDF を保持
	put(t, filepath.Join(w.Dir(), "main.tex"), strings.Replace(jaBody, "次の段落。", "\\nosuchcommand 次の段落。", 1))
	r, err = w.compile(bg, "pdflatex", quiet)
	must(t, err)
	if r.OK || len(r.Errors) == 0 || r.Errors[0].Line != 11 || !r.Errors[0].Main || r.Errors[0].Ja != `定義されていない命令です: \nosuchcommand` {
		t.Fatalf("%+v", r)
	}
	if w.previewMeta().Gen != good {
		t.Fatal("正常なPDFが失われた")
	}
	must(t, w.publishFailed())
	// 閉じ忘れ（補助ファイルが壊れやすい失敗）→ 修正後に復帰
	put(t, filepath.Join(w.Dir(), "main.tex"), strings.Replace(jaBody, "\\section{正規言語}", "\\section{正規言語", 1))
	r, err = w.compile(bg, "pdflatex", quiet)
	must(t, err)
	if r.OK {
		t.Fatal("失敗するはず")
	}
	put(t, w.buildPath("main.aux"), "\\relax \n\\@writefile{toc}{\\contentsline {sec")
	put(t, filepath.Join(w.Dir(), "main.tex"), jaBody)
	r, err = w.compile(bg, "pdflatex", quiet)
	must(t, err)
	if !r.OK {
		t.Fatalf("復帰しない: %+v", r)
	}
}

func TestCompileStop(t *testing.T) {
	w := compileWork(t, "pdflatex", "\\documentclass{article}\\begin{document}x\\loop\\iftrue\\repeat\\end{document}")
	ctx, cancel := context.WithTimeout(bg, time.Second)
	defer cancel()
	r, err := w.compile(ctx, "pdflatex", quiet)
	must(t, err)
	if !r.Stopped || r.Millis > 5000 {
		t.Fatalf("%+v", r)
	}
}

func TestShellEscapeOff(t *testing.T) {
	w := compileWork(t, "pdflatex", "\\documentclass{article}\\begin{document}x\\immediate\\write18{echo hacked > pwned.txt}\\end{document}")
	r, err := w.compile(bg, "pdflatex", quiet)
	must(t, err)
	if _, err := os.Stat(filepath.Join(w.Dir(), "pwned.txt")); err == nil || !r.OK {
		t.Fatal("外部コマンドが実行された")
	}
}

func TestOtherEngines(t *testing.T) {
	for eng, tex := range map[string]string{
		"lualatex": "\\documentclass{ltjtarticle}\n\\begin{document}\n\\section{縦書き}\n吾輩は猫である。名前はまだ無い。\n\nどこで生れたか頓と見当がつかぬ。\n\\end{document}\n",
		"xelatex":  "\\documentclass{article}\n\\usepackage{fontspec}\n\\setmainfont{IPAexMincho}\n\\begin{document}\n日本語の文章。\n\n二番目の段落。\n\\end{document}\n",
		"uplatex":  "\\documentclass[uplatex]{jsarticle}\n\\begin{document}\n\\section{見出し}\n日本語の文章。\n\n二番目の段落。\n\\end{document}\n",
	} {
		t.Run(eng, func(t *testing.T) {
			w := compileWork(t, eng, tex)
			r, err := w.compile(bg, eng, quiet)
			must(t, err)
			if !r.OK {
				t.Fatalf("%+v\n%s", r, tail(w.readLog(), 1500))
			}
			compareWithOfficial(t, w, 60)
		})
	}
}

func TestSyncTeXAgainstOfficial(t *testing.T) {
	compile := compileWork(t, "pdflatex", jaBody)
	r, err := compile.compile(bg, "pdflatex", quiet)
	must(t, err)
	if !r.OK {
		t.Fatal(r)
	}
	compareWithOfficial(t, compile, 100)
}

func TestBibliography(t *testing.T) {
	w := compileWork(t, "pdflatex", "\\documentclass{article}\\begin{document}See \\cite{k}.\\bibliographystyle{plain}\\bibliography{r}\\end{document}")
	put(t, filepath.Join(w.Dir(), "r.bib"), "@book{k,author={Kanazawa, M.},title={Learnable Classes},year=1998,publisher={CSLI}}")
	r, err := w.compile(bg, "pdflatex", quiet)
	must(t, err)
	b, _ := os.ReadFile(w.buildPath("main.bbl"))
	if !r.OK || !strings.Contains(string(b), "Kanazawa") || strings.Contains(w.readLog(), "undefined references") {
		t.Fatalf("%+v %s", r, b)
	}
}

// compareWithOfficial は、TeX Live 公式の synctex コマンドを正解として、自前の検索結果を無作為な点で照合する。
func compareWithOfficial(t *testing.T, w *Work, points int) {
	t.Helper()
	cli := findTeX(nil).find("synctex")
	if cli == "" {
		t.Skip("synctex コマンドがありません")
	}
	m := w.previewMeta()
	st, err := loadSyncTeX(w.previewFile(m.Gen, ".synctex.gz"), w.ID, w.projectFiles())
	must(t, err)
	pdf := w.previewFile(m.Gen, ".pdf")
	rng := rand.New(rand.NewSource(1))
	num := func(s, k string) float64 {
		x := regexp.MustCompile(`(?m)^` + k + `:(.*)$`).FindStringSubmatch(s)
		if x == nil {
			return math.NaN()
		}
		f, _ := strconv.ParseFloat(strings.TrimSpace(x[1]), 64)
		return f
	}
	exact, near, n := 0, 0, 0
	for tries := 0; n < points && tries < points*20; tries++ {
		page := 1 + rng.Intn(st.maxPage)
		var hs []stBox
		for _, b := range st.pages[page] {
			if b.horiz && len(b.nodes) > 2 && b.t > 0 {
				hs = append(hs, b)
			}
		}
		if len(hs) == 0 {
			continue
		}
		b := hs[rng.Intn(len(hs))]
		x := (b.h+rng.Float64()*b.w)*st.unit + st.offset
		y := (b.v-b.t/2)*st.unit + st.offset
		o, _ := exec.Command(cli, "edit", "-o", fmt.Sprintf("%d:%f:%f:%s", page, x, y, pdf)).CombinedOutput()
		want := num(string(o), "Line")
		if math.IsNaN(want) || !strings.Contains(string(o), "main.tex") {
			continue
		}
		_, got, ok := st.edit(page, x, y)
		n++
		if ok && float64(got) == want {
			exact++
		}
		if ok && math.Abs(float64(got)-want) <= 1 {
			near++
		} else {
			t.Logf("逆方向の相違 p%d (%.1f,%.1f): 公式 %v 行 / 自前 %d 行", page, x, y, want, got)
		}
	}
	t.Logf("PDF→原稿: %d点中 完全一致 %d、±1行以内 %d", n, exact, near)
	if n == 0 || float64(near) < 0.95*float64(n) {
		t.Errorf("公式 synctex との一致率が低い")
	}
	// 原稿 → PDF
	text, _, _ := w.readTex()
	total := strings.Count(text, "\n")
	first := strings.Count(text[:max(0, strings.Index(text, "\\begin{document}"))], "\n") // プリアンブルは組版結果を持たない
	var hit, cnt, back int
	for i := 0; i < points; i++ {
		line := first + 1 + rng.Intn(total-first)
		o, _ := exec.Command(cli, "view", "-i", fmt.Sprintf("%d:1:%s", line, filepath.Join(w.Dir(), ".")+"/./main.tex"), "-o", pdf).CombinedOutput()
		p := num(string(o), "Page")
		if math.IsNaN(p) {
			continue
		}
		v := num(string(o), "v")
		h0, w0 := num(string(o), "h"), num(string(o), "W")
		cnt++
		_, boxes := st.view("main.tex", line)
		ok := false
		for _, b := range boxes {
			// 基準線の上下が重なり、横方向も公式の箱と重なること
			if b.Page == int(p) && v >= b.Y-14 && v <= b.Y+b.H+14 && b.X <= h0+w0+2 && b.X+b.W >= h0-2 {
				ok = true
			}
		}
		if !ok && len(boxes) > 0 {
			// 公式の順方向検索はページ全体の箱を返すことがある。その場合は、こちらの答えの中央を
			// 公式の逆方向検索にかけ、元の行（前後2行以内）へ戻ることを確かめる
			b := boxes[len(boxes)/2]
			o, _ := exec.Command(cli, "edit", "-o", fmt.Sprintf("%d:%f:%f:%s", b.Page, b.X+b.W/2, b.Y+b.H/2, pdf)).CombinedOutput()
			if math.Abs(num(string(o), "Line")-float64(line)) <= 2 {
				ok = true
				back++
			}
		}
		if ok {
			hit++
		} else {
			t.Logf("順方向の相違 %d行: 公式 p%v v=%.1f / 自前 %v", line, p, v, boxes[:min(1, len(boxes))])
		}
	}
	t.Logf("原稿→PDF: %d行中 一致 %d（うち公式の逆検索で確認 %d）", cnt, hit, back)
	if cnt == 0 || float64(hit) < 0.9*float64(cnt) {
		t.Errorf("公式 synctex との一致率が低い")
	}
}

// KTW_REAL に実原稿のフォルダーを指定したときだけ実行（書き込みは一時コピーに対してのみ）
func TestRealManuscript(t *testing.T) {
	src := os.Getenv("KTW_REAL")
	if src == "" {
		t.Skip("KTW_REAL 未指定")
	}
	w := compileWork(t, "pdflatex", "x")
	must(t, os.RemoveAll(w.Dir()))
	must(t, os.CopyFS(w.Dir(), os.DirFS(src)))
	for i := 0; i < 2; i++ {
		r, err := w.compile(bg, "pdflatex", quiet)
		must(t, err)
		t.Logf("%d回目: ok=%v %d pass %dms", i+1, r.OK, r.Passes, r.Millis)
		if !r.OK {
			t.Fatalf("%+v", r.Errors)
		}
	}
	s := time.Now()
	m := w.previewMeta()
	_, err := loadSyncTeX(w.previewFile(m.Gen, ".synctex.gz"), w.ID, w.projectFiles())
	must(t, err)
	t.Logf("SyncTeX 読み込み %dms", time.Since(s).Milliseconds())
	compareWithOfficial(t, w, 300)
}

func TestProtocol(t *testing.T) {
	h := &Home{t.TempDir()}
	put(t, h.path("config", "contents.json"), `{"contents":[{"id":"t","title":"試験","repository":"o/r","directory":"d"}]}`)
	big := strings.Repeat("長い原稿。", 200000)
	put(t, h.path("works", "t", "main.tex"), big)
	var in, out bytes.Buffer
	send := func(s string) {
		n := len(s)
		in.Write([]byte{byte(n), byte(n >> 8), byte(n >> 16), byte(n >> 24)})
		in.WriteString(s)
	}
	send(`{"id":1,"cmd":"read","args":{"work":"t"}}`)
	send(`{"id":2,"cmd":"exec","args":{"cmd":"calc.exe"}}`)
	send(`{"id":3,"cmd":"read","args":{"work":"../../etc"}}`)
	serve(h, &in, &out)
	b := out.Bytes()
	var all []string
	for len(b) > 0 {
		n := int(b[0]) | int(b[1])<<8 | int(b[2])<<16 | int(b[3])<<24
		if n > 1<<20 {
			t.Fatal("1MB を超える応答")
		}
		all = append(all, string(b[4:4+n]))
		b = b[4+n:]
	}
	s := strings.Join(all, "\n")
	if !strings.Contains(s, "未対応の命令") || !strings.Contains(s, "登録されていません") || len(all) < 5 {
		t.Fatal(s[:500])
	}
}

// KTW_GITHUB=1 のときだけ、本物の GitHub から取得のみを試す（変更が無いため送信は発生しない）
func TestRealGitHubReadOnly(t *testing.T) {
	if os.Getenv("KTW_GITHUB") == "" {
		t.Skip("KTW_GITHUB 未指定")
	}
	h := &Home{filepath.Join(t.TempDir(), "KuriTexWork")}
	b, err := os.ReadFile("../../config/contents.json")
	must(t, err)
	put(t, h.path("config", "contents.json"), string(b))
	w, err := h.work("kanazawa")
	must(t, err)
	s := time.Now()
	must(t, w.fetchInitial(bg, func(m string) { t.Log(m) }))
	t.Logf("初回取得 %.1f秒、%dファイル", time.Since(s).Seconds(), len(w.projectFiles()))
	r, err := w.update(bg, quiet)
	must(t, err)
	if r.Status != "uptodate" {
		t.Fatalf("%+v", r)
	}
	t.Log(sh(t, w.repoDir(), "git", "count-objects", "-vH"))
}

// ---- バージョン更新 ----

func upgradeFixture(t *testing.T, ver string, alter func(dir string, rel *release)) (*Home, func() string) {
	f := newFixture(t)
	gh := filepath.Join(filepath.Dir(filepath.Dir(f.remote)), "growupkuriyama-hub", "Papers.git")
	wc := filepath.Join(t.TempDir(), "p")
	must(t, os.MkdirAll(filepath.Dir(gh), 0o755))
	sh(t, "/", "git", "init", "-q", "--bare", gh)
	sh(t, gh, "git", "config", "uploadpack.allowFilter", "true")
	sh(t, gh, "git", "config", "uploadpack.allowAnySHA1InWant", "true")
	sh(t, "/", "git", "clone", "-q", gh, wc)
	d := filepath.Join(wc, filepath.FromSlash(upgradeDir))
	man := func(v, k string) string { return fmt.Sprintf(`{"version":%q,"key":%q}`, v, k) }
	for _, n := range []string{"editor.html", "app.js", "background.js"} {
		put(t, f.home.path("extension", n), "old "+n)
		put(t, filepath.Join(d, "extension", n), "new "+n)
	}
	put(t, f.home.path("extension", "manifest.json"), man(version, "K"))
	put(t, f.home.path("extension", "gone.txt"), "old")
	put(t, f.home.path("app", hostExe), "old exe")
	put(t, f.home.path("works", "kanazawa", "main.tex"), "未同期の原稿")
	put(t, f.home.path("data", "backups", "kanazawa", "x.tex"), "控え")
	put(t, f.home.path("data", "state", "kanazawa.json"), "{}")
	put(t, filepath.Join(d, "extension", "manifest.json"), man(ver, "K"))
	put(t, filepath.Join(d, filepath.FromSlash(hostInRepo)), "#!/bin/sh\necho KuriTexWork host "+ver+"\n")
	put(t, filepath.Join(d, "config", "contents.json"), `{"contents":[{"id":"kanazawa","title":"金澤文法","repository":"o/r","directory":"d"},{"id":"new","title":"新作","repository":"o/r","directory":"e"}]}`)
	r := &release{Version: ver, Notes: []string{"変更"}, Files: map[string]string{}}
	filepath.Walk(d, func(p string, i os.FileInfo, _ error) error {
		if n, _ := filepath.Rel(d, p); !i.IsDir() && !strings.HasPrefix(n, "config") {
			b, _ := os.ReadFile(p)
			r.Files[filepath.ToSlash(n)] = hashOf(b)
		}
		return nil
	})
	if alter != nil {
		alter(d, r)
	}
	if r.Version != "" {
		b, _ := json.Marshal(r)
		put(t, filepath.Join(d, "release.json"), string(b))
	}
	sh(t, wc, "git", "add", "-A")
	sh(t, wc, "git", "commit", "-qm", "r")
	sh(t, wc, "git", "push", "-q", "origin", "HEAD:main")
	snap := func() string {
		var s strings.Builder
		for _, x := range []string{"extension", "app", "works", "config"} {
			for n, b := range readTree(f.home.path(x)) {
				_ = b
				s.WriteString(n + hashOf(b)[:8] + "\n")
			}
		}
		l := strings.Split(s.String(), "\n")
		sort.Strings(l)
		return strings.Join(l, "\n")
	}
	return f.home, snap
}

func TestUpgrade(t *testing.T) {
	h, _ := upgradeFixture(t, "9.0.0", nil)
	i, err := h.upgradeCheck(bg)
	must(t, err)
	if !i.Newer || i.Latest != "9.0.0" || i.Notes[0] != "変更" {
		t.Fatalf("%+v", i)
	}
	must(t, h.upgrade(bg, "9.0.0", quiet))
	e := readTree(h.path("extension"))
	x, _ := os.ReadFile(h.path("app", hostExe))
	tex, _ := os.ReadFile(h.path("works", "kanazawa", "main.tex"))
	bk, _ := os.ReadFile(h.path("data", "backups", "kanazawa", "x.tex"))
	if string(e["app.js"]) != "new app.js" || e["gone.txt"] != nil || !strings.Contains(string(x), "9.0.0") || string(tex) != "未同期の原稿" || string(bk) != "控え" {
		t.Fatal("更新結果が正しくない")
	}
	if p := readTree(h.path("data", "previous-version")); string(p["extension/app.js"]) != "old app.js" || string(p[hostExe]) != "old exe" {
		t.Fatal("旧版の控えがない")
	}
}

func TestUpgradeRefusals(t *testing.T) {
	for name, c := range map[string]func(string, *release){
		"改変": func(d string, _ *release) {
			os.WriteFile(filepath.Join(d, "extension", "app.js"), []byte("evil"), 0o644)
		},
		"欠落": func(d string, _ *release) { os.Remove(filepath.Join(d, "extension", "app.js")) },
		"ID変更": func(d string, r *release) {
			b := []byte(`{"version":"9.0.0","key":"X"}`)
			os.WriteFile(filepath.Join(d, "extension", "manifest.json"), b, 0o644)
			r.Files["extension/manifest.json"] = hashOf(b)
		},
		"領域外": func(_ string, r *release) { r.Files["extension/../../config/contents.json"] = "x" },
		"起動しない exe": func(d string, r *release) {
			b := []byte("#!/bin/sh\nexit 1\n")
			os.WriteFile(filepath.Join(d, filepath.FromSlash(hostInRepo)), b, 0o755)
			r.Files[hostInRepo] = hashOf(b)
		},
	} {
		t.Run(name, func(t *testing.T) {
			h, snap := upgradeFixture(t, "9.0.0", c)
			before := snap()
			if err := h.upgrade(bg, "9.0.0", quiet); err == nil {
				t.Fatal("拒否されるはず")
			}
			if snap() != before {
				t.Fatal("今の版が変わった")
			}
		})
	}
	// 途中まで書けて失敗した場合は元に戻る
	h, _ := upgradeFixture(t, "9.0.0", nil)
	must(t, os.Remove(h.path("extension", "editor.html")))
	must(t, os.MkdirAll(h.path("extension", "editor.html"), 0o755)) // 同名フォルダーで書き込みを失敗させる
	if err := h.upgrade(bg, "9.0.0", quiet); err == nil {
		t.Fatal("失敗するはず")
	}
	if b, _ := os.ReadFile(h.path("app", hostExe)); string(b) != "old exe" {
		t.Fatal("補助プログラムが戻っていない")
	}
	if b, _ := os.ReadFile(h.path("extension", "app.js")); string(b) != "old app.js" {
		t.Fatal("拡張機能が戻っていない")
	}
	// ソースだけ進み、正式版が未登録なら更新しない
	h, _ = upgradeFixture(t, "9.0.0", func(_ string, r *release) { r.Version = "" })
	if _, err := h.upgradeCheck(bg); code(err) != "norelease" {
		t.Fatal(err)
	}
	for _, c := range [][2]string{{"1.10.0", "1.9.9"}, {"2.0.0", "1.1.0"}, {"1.1.1", "1.1"}} {
		if !newerVersion(c[0], c[1]) || newerVersion(c[1], c[0]) || newerVersion(c[0], c[0]) {
			t.Fatal(c)
		}
	}
}

func TestOfficialContents(t *testing.T) {
	h := &Home{t.TempDir()}
	e := func(id, title string) string {
		return `{"id":"` + id + `","title":"` + title + `","repository":"o/r","directory":"d"}`
	}
	titles := func() string {
		c, err := h.loadConfig()
		must(t, err)
		var s []string
		for _, x := range c.Contents {
			s = append(s, x.Title)
		}
		return strings.Join(s, ",") + fmt.Sprint(len(c.Problems)) + c.Tools.Git
	}
	put(t, h.path("extension", "contents.json"), `{"contents":[`+e("a", "公式A")+`,`+e("b", "公式B")+`]}`)
	if s := titles(); s != "公式A,公式B0" {
		t.Fatal(s)
	}
	put(t, h.path("config", "contents.json"), `{"contents":[`+e("x", "手元X")+`,`+e("a", "旧A")+`],"tools":{"git":"G"}}`)
	if s := titles(); s != "公式A,公式B,手元X0G" {
		t.Fatal(s)
	}
	put(t, h.path("config", "contents.json"), `{壊れた`)
	if s := titles(); s != "公式A,公式B1" { // 手元の設定が壊れていても公式の作品は開ける
		t.Fatal(s)
	}
	b, err := readConfig("../../config/contents.json") // 配布する一覧そのものの検査
	must(t, err)
	if len(b.Problems) > 0 || len(b.Contents) < 8 {
		t.Fatalf("%v", b.Problems)
	}
}

func TestUpgradeContentsOnly(t *testing.T) {
	h, _ := upgradeFixture(t, version, nil) // 本体の版は同じ
	put(t, h.path("extension", "contents.json"), `{"contents":[{"id":"kanazawa","title":"旧名","repository":"o/r","directory":"d"},{"id":"gone","title":"外す作品","repository":"o/r","directory":"g"}]}`)
	mine, _ := os.ReadFile(h.path("config", "contents.json"))
	i, err := h.upgradeCheck(bg)
	must(t, err)
	if i.Newer || i.Contents == "" || strings.Join(i.Works, "|") != "設定の変更: 金澤文法|追加: 新作|一覧から外す: 外す作品（原稿はこのPCに残ります）" {
		t.Fatalf("%+v", i)
	}
	if h.upgradeContents(bg, "x") == nil {
		t.Fatal("確認していない内容を取り込んだ")
	}
	must(t, h.upgradeContents(bg, i.Contents))
	i, err = h.upgradeCheck(bg)
	must(t, err)
	tex, _ := os.ReadFile(h.path("works", "kanazawa", "main.tex"))
	now, _ := os.ReadFile(h.path("config", "contents.json"))
	app, _ := os.ReadFile(h.path("extension", "app.js"))
	if i.Contents != "" || string(tex) != "未同期の原稿" || string(now) != string(mine) || string(app) != "old app.js" {
		t.Fatal("一覧以外が変わったか、反映されていない")
	}
	// 誤りのある一覧は取り込まない
	h, _ = upgradeFixture(t, version, func(d string, _ *release) {
		os.WriteFile(filepath.Join(d, "config", "contents.json"), []byte(`{"contents":[{"id":"x","title":"x","repository":"o/r","directory":"../x"}]}`), 0o644)
	})
	if _, err := h.upgradeCheck(bg); code(err) != "upgrade" {
		t.Fatal(err)
	}
}

// リフレッシュは統合せず GitHub の内容にする。送信はせず、未送信の変更は控える
func TestRefreshOverwrites(t *testing.T) {
	f := newFixture(t)
	must(t, f.w.fetchInitial(bg, quiet))
	f.edit("Paragraph 50 ", "LOCAL50 ")
	f.otherEdit("Paragraph 10 ", "REMOTE10 ")
	want := f.show(testDir + "/main.tex")
	for i, n := range []int{1, 0} {
		pulled, lost, err := f.w.overwrite(bg, nil)
		must(t, err)
		text, _, _ := f.w.readTex()
		if len(pulled) != n || lost != n || text != want || f.show(testDir+"/main.tex") != want {
			t.Fatalf("%d: %v %d", i, pulled, lost)
		}
	}
	m, _ := filepath.Glob(filepath.Join(f.w.dataDir("backups"), overwrittenDir, "*", "main.tex"))
	if len(m) != 1 || !strings.Contains(slurp(t, m[0]), "LOCAL50") {
		t.Fatal(m)
	}
	r, err := f.w.update(bg, quiet)
	must(t, err)
	if r.Status != "uptodate" {
		t.Fatalf("upload: %+v", r)
	}
}
