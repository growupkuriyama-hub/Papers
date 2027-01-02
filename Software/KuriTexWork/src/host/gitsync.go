package main

// GitHub 同期。
//
// 方針:
//  - 作品ごとに独立した bare リポジトリを depth 1 + blob:none で作り、対象フォルダーの中身だけを取得する。
//    （他の資料はファイル名の一覧情報だけで、中身は一切取得しない）
//  - 作業フォルダーには git の管理情報を置かず、base（前回同期）/ remote / local の三者比較で同期する。
//  - コミットは必ず最新の remote の直後に積み、対象フォルダー以外が変わらないことを確認してから
//    通常の push をする。force push は行わない。

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha1"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"
	"time"
)

type entry struct{ mode, sha string }

type git struct {
	bin, dir string
	extra    []string
}

func (w *Work) remoteURL() string { return "https://github.com/" + w.Repository + ".git" }
func (w *Work) repoDir() string   { return w.home.path("data", "repos", w.ID+".git") }
func (w *Work) remoteRef() string { return "refs/remotes/origin/" + w.Branch }

const baseRef = "refs/ktw/base"

func (w *Work) git(dir string) (*git, error) { return w.home.newGit(w.conf, dir) }

var noHelper sync.Map // git の場所 → credential.helper が未設定か

func (h *Home) newGit(conf *Config, dir string) (*git, error) {
	bin := findGit(conf)
	if bin == "" {
		return nil, &AppError{Code: "nogit", Msg: "Git for Windows が見つかりません。インストール後に Chrome を再起動してください。", Detail: "https://gitforwindows.org/\nまたはコマンドプロンプトで: winget install --id Git.Git -e"}
	}
	g := &git{bin: bin, dir: dir, extra: []string{
		"-c", "gc.auto=0", "-c", "maintenance.auto=false", "-c", "core.fsmonitor=false",
		"-c", "core.hooksPath=" + h.path("data", "nohooks"), // リポジトリ内外のフックを実行しない
		"-c", "commit.gpgSign=false", "-c", "core.quotePath=false",
	}}
	if runtime.GOOS == "windows" {
		// 調べるのは1回だけ（Windows では git の起動が遅く、作品ごとに調べると積み重なる）
		none, ok := noHelper.Load(bin)
		if !ok {
			out, _ := exec1(context.Background(), &git{bin: bin}, nil, nil, "config", "--get-all", "credential.helper")
			none = len(bytes.TrimSpace(out)) == 0
			noHelper.Store(bin, none)
		}
		if none.(bool) {
			g.extra = append(g.extra, "-c", "credential.helper=manager")
		}
	}
	return g, nil
}

type gitError struct {
	code   int
	stderr string
}

func (e *gitError) Error() string { return e.stderr }

func exec1(ctx context.Context, g *git, env []string, in []byte, args ...string) ([]byte, error) {
	all := append([]string{}, g.extra...)
	cmd := exec.CommandContext(ctx, g.bin, append(all, args...)...)
	if g.dir != "" {
		cmd.Dir = g.dir
		env = append(env, "GIT_DIR="+g.dir)
	}
	cmd.Env = append(os.Environ(), "GIT_TERMINAL_PROMPT=0", "LC_ALL=C", "LANG=C")
	cmd.Env = append(cmd.Env, env...)
	hideWindow(cmd)
	cmd.Cancel = func() error { return killTree(cmd) }
	cmd.WaitDelay = 3 * time.Second
	if in != nil {
		cmd.Stdin = bytes.NewReader(in)
	}
	var out, errb bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &errb
	err := cmd.Run()
	var ee *exec.ExitError
	if errors.As(err, &ee) {
		return out.Bytes(), &gitError{ee.ExitCode(), strings.ToValidUTF8(errb.String(), "?")}
	}
	return out.Bytes(), err
}

func (g *git) out(ctx context.Context, args ...string) (string, error) {
	b, err := exec1(ctx, g, nil, nil, args...)
	return strings.TrimSpace(string(b)), err
}

// explainGit は通信・認証まわりの失敗を日本語にする。
func explainGit(err error, what string) error {
	var ge *gitError
	if !errors.As(err, &ge) {
		return &AppError{Code: "git", Msg: what + "に失敗しました。", Detail: err.Error()}
	}
	s := ge.stderr
	has := func(xs ...string) bool {
		for _, x := range xs {
			if strings.Contains(s, x) {
				return true
			}
		}
		return false
	}
	msg, code := what+"に失敗しました。", "git"
	switch {
	case has("Could not resolve host", "Failed to connect", "Couldn't connect", "Connection timed out", "Connection reset", "Network is unreachable", "unable to connect", "Recv failure", "Send failure"):
		msg, code = "GitHub に接続できません（オフラインの可能性があります）。執筆と組版はこのまま続けられます。", "offline"
	case has("Authentication failed", "could not read Username", "could not read Password", "terminal prompts disabled", "Invalid username"):
		msg, code = "GitHub の認証ができませんでした。同じ操作をもう一度行い、表示される GitHub のサインイン画面で許可してください。", "auth"
	case has("Repository not found", "not found", "returned error: 404"):
		msg, code = "リポジトリが見つかりません。GitHub にサインインしたアカウントに閲覧権限があるか確認してください。", "notfound"
	case has("couldn't find remote ref"):
		msg, code = "指定されたブランチが GitHub にありません。", "notfound"
	case has("returned error: 403", "Permission to", "protected branch"):
		msg, code = "このリポジトリへの書き込みが許可されていません。", "forbidden"
	case has("No space left"):
		msg = "ディスクの空き容量が不足しています。"
	}
	return &AppError{Code: code, Msg: msg, Detail: strings.TrimSpace(s)}
}

func (w *Work) fetch(ctx context.Context, g *git) error {
	return w.fetchRef(ctx, g, "refs/heads/"+w.Branch)
}

func (w *Work) fetchRef(ctx context.Context, g *git, ref string) error {
	_, err := exec1(ctx, g, nil, nil, "fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none",
		"--recurse-submodules=no", "origin", "+"+ref+":"+w.remoteRef())
	if err != nil {
		return explainGit(err, "GitHub からの取得")
	}
	return nil
}

// fetchBlobs は必要なファイルの中身だけを 1 回の通信でまとめて取得する。
func fetchBlobs(ctx context.Context, g *git, shas []string) error {
	if len(shas) == 0 {
		return nil
	}
	_, err := exec1(ctx, g, nil, []byte(strings.Join(shas, "\n")+"\n"), "-c", "fetch.negotiationAlgorithm=noop",
		"fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--recurse-submodules=no", "--filter=blob:none", "origin", "--stdin")
	if err != nil {
		return explainGit(err, "GitHub からのファイル取得")
	}
	return nil
}

func readBlobs(ctx context.Context, g *git, shas []string) (map[string][]byte, error) {
	m := map[string][]byte{}
	if len(shas) == 0 {
		return m, nil
	}
	b, err := exec1(ctx, g, nil, []byte(strings.Join(shas, "\n")+"\n"), "cat-file", "--batch")
	if err != nil {
		return nil, explainGit(err, "ファイルの展開")
	}
	r := bufio.NewReader(bytes.NewReader(b))
	for range shas {
		head, err := r.ReadString('\n')
		var sha, typ string
		var n int
		if err == nil {
			_, err = fmt.Sscanf(head, "%s %s %d", &sha, &typ, &n)
		}
		if err != nil || typ != "blob" {
			return nil, &AppError{Code: "git", Msg: "GitHub のファイルを読み出せませんでした。", Detail: head}
		}
		data := make([]byte, n)
		if _, err := io.ReadFull(r, data); err != nil {
			return nil, err
		}
		r.ReadByte()
		m[sha] = data
	}
	return m, nil
}

// PDF・補助ファイル・隠しファイルは同期の対象外
var auxExt = map[string]bool{}

func init() {
	for _, e := range strings.Fields(".aux .log .out .toc .lof .lot .synctex .gz .fdb_latexmk .fls .bbl .blg .bcf .idx .ind .ilg .nav .snm .vrb .dvi .xdv .run.xml .bak .tmp .busy") {
		auxExt[e] = true
	}
}

// 新規にローカルへ置かれたファイルのうち、GitHub へ追加してよい種類
var newExt = map[string]bool{".tex": true, ".bib": true, ".sty": true, ".cls": true, ".bst": true, ".png": true, ".jpg": true, ".jpeg": true, ".pdf": true, ".eps": true, ".svg": true, ".md": true, ".txt": true, ".csv": true, ".tikz": true}

func (w *Work) excluded(rel string) bool { return rel == w.Pdf || rel == w.jobname()+".pdf" }

func (w *Work) tree(ctx context.Context, g *git, ref string) (map[string]entry, error) {
	b, err := exec1(ctx, g, nil, nil, "ls-tree", "-r", "-z", "--full-tree", ref, "--", w.Directory+"/")
	if err != nil {
		return nil, explainGit(err, "ファイル一覧の取得")
	}
	return w.parseTree(b), nil
}

// parseTree は ls-tree -r -z の出力から、この作品のファイルを取り出す。
func (w *Work) parseTree(b []byte) map[string]entry {
	m := map[string]entry{}
	for _, rec := range strings.Split(string(b), "\x00") {
		meta, full, ok := strings.Cut(rec, "\t")
		f := strings.Fields(meta)
		if !ok || len(f) != 3 || f[1] != "blob" || (f[0] != "100644" && f[0] != "100755") {
			continue // シンボリックリンクやサブモジュールは取り込まない
		}
		rel, ok := strings.CutPrefix(full, w.Directory+"/")
		if !ok || !safeRel(rel) || w.excluded(rel) {
			continue
		}
		m[rel] = entry{f[0], f[2]}
	}
	return m
}

func blobSHA(b []byte) string {
	h := sha1.New()
	fmt.Fprintf(h, "blob %d\x00", len(b))
	h.Write(b)
	return hex.EncodeToString(h.Sum(nil))
}

func (w *Work) fetchInitial(ctx context.Context, progress func(string)) error {
	unlock, err := w.lock("sync", 5*time.Second)
	if err != nil {
		return err
	}
	defer unlock()
	if w.ready() {
		return nil
	}
	if list, err := os.ReadDir(w.Dir()); err == nil && len(list) > 0 {
		return fail("exists", "作業フォルダーに別のファイルがあるため、取得を中止しました: %s", w.Dir())
	}
	tmp := w.repoDir() + ".new"
	os.RemoveAll(tmp)
	if err := os.MkdirAll(tmp, 0o755); err != nil {
		return err
	}
	defer os.RemoveAll(tmp)
	g, err := w.git(tmp)
	if err != nil {
		return err
	}
	if err := w.initRepo(ctx, g); err != nil {
		return err
	}
	progress("GitHub に接続しています（初回はサインイン画面が開きます）")
	if err := w.fetch(ctx, g); err != nil {
		return err
	}
	t, err := w.tree(ctx, g, w.remoteRef())
	if err != nil {
		return err
	}
	if _, ok := t[w.Tex]; !ok {
		return fail("notfound", "GitHub に原稿が見つかりません: %s/%s", w.Directory, w.Tex)
	}
	shas := uniqueSHAs(t)
	progress(fmt.Sprintf("「%s」のファイルを取得しています（%d件）", w.Title, len(t)))
	if err := fetchBlobs(ctx, g, shas); err != nil {
		return err
	}
	blobs, err := readBlobs(ctx, g, shas)
	if err != nil {
		return err
	}
	stage := w.home.path("works", ".new-"+w.ID)
	os.RemoveAll(stage)
	defer os.RemoveAll(stage)
	if err := os.MkdirAll(stage, 0o755); err != nil {
		return err
	}
	r, err := os.OpenRoot(stage)
	if err != nil {
		return err
	}
	for rel, e := range t {
		if err := writeIn(r, rel, blobs[e.sha]); err != nil {
			r.Close()
			return &AppError{Code: "io", Msg: "ファイルを書き込めません: " + rel, Detail: err.Error()}
		}
	}
	r.Close()
	if _, err := g.out(ctx, "update-ref", baseRef, w.remoteRef()); err != nil {
		return explainGit(err, "同期情報の記録")
	}
	// すべて揃ってから本来の場所へ移す
	os.RemoveAll(w.repoDir())
	if err := retry(func() error { return os.Rename(tmp, w.repoDir()) }); err != nil {
		return err
	}
	os.Remove(w.Dir())
	return retry(func() error { return os.Rename(stage, w.Dir()) })
}

func (w *Work) initRepo(ctx context.Context, g *git) error {
	for _, a := range [][]string{
		{"init", "--quiet", "--bare"},
		{"config", "remote.origin.url", w.remoteURL()},
		{"config", "core.longPaths", "true"},
		{"config", "core.autocrlf", "false"},
	} {
		if _, err := g.out(ctx, a...); err != nil {
			return explainGit(err, "作業用リポジトリの準備")
		}
	}
	return nil
}

func uniqueSHAs(ms ...map[string]entry) []string {
	seen := map[string]bool{}
	var out []string
	for _, m := range ms {
		for _, e := range m {
			if !seen[e.sha] {
				seen[e.sha] = true
				out = append(out, e.sha)
			}
		}
	}
	sort.Strings(out)
	return out
}

type conflictFile struct {
	Path    string `json:"path"`
	Text    bool   `json:"text"`    // 両方の内容を原稿に入れて直せるか
	Deleted bool   `json:"deleted"` // GitHub 側で削除された
}

type updateResult struct {
	Status     string         `json:"status"` // uptodate pushed pulled merged conflict
	Pushed     []string       `json:"pushed"`
	Pulled     []string       `json:"pulled"`
	Conflicts  []conflictFile `json:"conflicts"`
	TexChanged bool           `json:"texChanged"`
}

// リフレッシュと全刷新が使う makePlan の選択。統合せず、GitHub にあるファイルはすべて GitHub の内容にする
const overwriteAll = "overwrite"

type pending struct {
	Remote string `json:"remote"`
	Folder string `json:"folder"`
}

type change struct {
	rel  string
	old  []byte // 計画時のローカル内容（nil = 無かった）
	data []byte // 書き込む内容（nil = 削除）
}

type plan struct {
	push      map[string][]byte // GitHub へ送る内容
	mode      map[string]string
	local     []change // ローカルへ反映する変更
	conflicts []conflictFile
	sides     map[string][3][]byte // 競合ファイルの local, base, remote
}

func isText(b []byte) bool { return bytes.IndexByte(b[:min(len(b), 8000)], 0) < 0 }

func hasMarkers(b []byte) bool {
	b = append([]byte("\n"), b...)
	return bytes.Contains(b, []byte("\n<<<<<<< ")) && bytes.Contains(b, []byte("\n>>>>>>> "))
}

// merge3 は行単位の三者統合。clean=false のとき data には両方の内容が目印付きで入る。
func (w *Work) merge3(ctx context.Context, g *git, local, base, remote []byte) (data []byte, clean bool, err error) {
	dir, err := os.MkdirTemp(w.home.path("data"), "merge-")
	if err != nil {
		return nil, false, err
	}
	defer os.RemoveAll(dir)
	var f [3]string
	for i, b := range [][]byte{local, base, remote} {
		f[i] = filepath.Join(dir, fmt.Sprint(i))
		if err := os.WriteFile(f[i], b, 0o600); err != nil {
			return nil, false, err
		}
	}
	out, err := exec1(ctx, g, nil, nil, "merge-file", "-p", "-L", "このPCの内容", "-L", "前回の同期時", "-L", "GitHubの内容", f[0], f[1], f[2])
	var ge *gitError
	if errors.As(err, &ge) && ge.code > 0 && ge.code < 128 {
		return out, false, nil
	}
	return out, err == nil, err
}

func (w *Work) makePlan(ctx context.Context, g *git, base, remote string, choice string) (*plan, error) {
	bt, err := w.tree(ctx, g, base)
	if err != nil {
		return nil, err
	}
	rt, err := w.tree(ctx, g, remote)
	if err != nil {
		return nil, err
	}
	need := map[string]entry{}
	for p, e := range rt {
		if bt[p].sha != e.sha {
			need[p] = e
		}
	}
	got := map[string][]byte{} // まとめて読み出した内容
	if choice == "" || choice == overwriteAll {
		if err := fetchBlobs(ctx, g, uniqueSHAs(need)); err != nil {
			return nil, err
		}
		if got, err = readBlobs(ctx, g, uniqueSHAs(need)); err != nil {
			return nil, err
		}
	}
	root, err := w.root()
	if err != nil {
		return nil, err
	}
	defer root.Close()
	local := map[string][]byte{}
	for _, p := range w.projectFiles() {
		_, inB := bt[p]
		_, inR := rt[p]
		if w.excluded(p) || !safeRel(p) || (!inB && !inR && (auxExt[path.Ext(p)] || !newExt[strings.ToLower(path.Ext(p))])) {
			continue
		}
		b, err := readIn(root, p)
		if err != nil {
			return nil, &AppError{Code: "io", Msg: "ファイルを読み込めません: " + p, Detail: err.Error()}
		}
		if b == nil {
			b = []byte{}
		}
		local[p] = b
	}
	all := map[string]bool{}
	for p := range bt {
		all[p] = true
	}
	for p := range rt {
		all[p] = true
	}
	for p := range local {
		all[p] = true
	}
	paths := make([]string, 0, len(all))
	for p := range all {
		paths = append(paths, p)
	}
	sort.Strings(paths)

	pl := &plan{push: map[string][]byte{}, mode: map[string]string{}, sides: map[string][3][]byte{}}
	blob := func(e entry) ([]byte, error) {
		if b, ok := got[e.sha]; ok {
			return b, nil
		}
		m, err := readBlobs(ctx, g, []string{e.sha})
		if err != nil {
			return nil, err
		}
		return m[e.sha], nil
	}
	for _, p := range paths {
		b, inB := bt[p]
		r, inR := rt[p]
		l, inL := local[p]
		ls := ""
		if inL {
			ls = blobSHA(l)
		}
		mode := "100644"
		if inR {
			mode = r.mode
		}
		take := func() error {
			var data []byte
			if inR {
				if data, err = blob(r); err != nil {
					return err
				}
			}
			pl.local = append(pl.local, change{p, l, data})
			return nil
		}
		switch {
		case ls == r.sha: // 同じ内容（双方に無い場合も含む）
		case !inL:
			// ローカルで消えたファイルは GitHub から復元する。GitHub 側は削除しない
			if inR {
				if err := take(); err != nil {
					return nil, err
				}
			}
		case choice == overwriteAll:
			if inB || inR { // PC だけにある新規ファイルは残す
				if err := take(); err != nil {
					return nil, err
				}
			}
		case inB && ls == b.sha: // GitHub 側だけ変更
			if err := take(); err != nil {
				return nil, err
			}
		case r.sha == b.sha: // ローカル側だけ変更（新規を含む）
			pl.push[p], pl.mode[p] = l, mode
		default: // 双方が変更
			var bd, rd []byte
			if inR {
				if rd, err = blob(r); err != nil {
					return nil, err
				}
			}
			if inB {
				if bd, err = blob(b); err != nil {
					return nil, err
				}
			}
			text := inR && isText(l) && isText(rd) && isText(bd)
			var merged []byte
			if text {
				var clean bool
				merged, clean, err = w.merge3(ctx, g, l, bd, rd)
				if err != nil {
					return nil, err
				}
				if clean {
					pl.push[p], pl.mode[p] = merged, mode
					pl.local = append(pl.local, change{p, l, merged})
					continue
				}
			}
			switch choice {
			case "mine":
			case "theirs":
				if err := take(); err != nil {
					return nil, err
				}
			case "both":
				if text {
					pl.local = append(pl.local, change{p, l, merged})
				}
			default:
				pl.conflicts = append(pl.conflicts, conflictFile{p, text, !inR})
				pl.sides[p] = [3][]byte{l, bd, rd}
			}
		}
	}
	return pl, nil
}

func (w *Work) openRepo(ctx context.Context) (*git, error) {
	if _, err := os.Stat(w.repoDir()); err != nil {
		return nil, fail("norepo", "この作品の同期情報がありません。作業フォルダーの内容を退避してから、もう一度開いてください。")
	}
	g, err := w.git(w.repoDir())
	if err != nil {
		return nil, err
	}
	if u, _ := g.out(ctx, "config", "remote.origin.url"); u != w.remoteURL() {
		return nil, fail("moved", "設定ファイルのリポジトリが、取得時と異なるため同期を中止しました（取得時: %s）。", u)
	}
	return g, nil
}

func (w *Work) update(ctx context.Context, progress func(string)) (*updateResult, error) {
	unlock, err := w.lock("sync", 200*time.Millisecond)
	if err != nil {
		return nil, fail("busy", "この作品は別のタブで更新中です。")
	}
	defer unlock()
	g, err := w.openRepo(ctx)
	if err != nil {
		return nil, err
	}
	for try := 1; ; try++ {
		progress("GitHub の最新状態を確認しています")
		if err := w.fetch(ctx, g); err != nil {
			return nil, err
		}
		remote, err := g.out(ctx, "rev-parse", w.remoteRef())
		if err != nil {
			return nil, explainGit(err, "最新状態の確認")
		}
		pl, err := w.makePlan(ctx, g, baseRef, remote, "")
		if err != nil {
			return nil, err
		}
		if len(pl.conflicts) > 0 {
			if err := w.saveConflict(pl, remote); err != nil {
				return nil, err
			}
			return &updateResult{Status: "conflict", Pushed: []string{}, Pulled: []string{}, Conflicts: pl.conflicts}, nil
		}
		if err := w.guard(pl); err != nil {
			return nil, err
		}
		tip := remote
		if len(pl.push) > 0 {
			progress("GitHub へ送信しています")
			tip, err = w.commit(ctx, g, remote, pl)
			if err != nil {
				return nil, err
			}
			_, err = exec1(ctx, g, nil, nil, "push", "--quiet", "--no-verify", "--recurse-submodules=no", "origin", tip+":refs/heads/"+w.Branch)
			if err != nil {
				var ge *gitError
				if errors.As(err, &ge) && try < 4 && (strings.Contains(ge.stderr, "non-fast-forward") || strings.Contains(ge.stderr, "fetch first") || strings.Contains(ge.stderr, "cannot lock ref") || strings.Contains(ge.stderr, "stale info")) {
					continue // 送信直前に GitHub 側が進んだ。取り直して再確認する
				}
				return nil, explainGit(err, "GitHub への送信")
			}
		}
		res := &updateResult{Status: "uptodate", Pushed: []string{}, Pulled: []string{}, Conflicts: []conflictFile{}}
		for p := range pl.push {
			res.Pushed = append(res.Pushed, p)
		}
		sort.Strings(res.Pushed)
		for _, c := range pl.local {
			res.Pulled = append(res.Pulled, c.rel)
			res.TexChanged = res.TexChanged || c.rel == w.Tex
		}
		if err := w.apply(ctx, g, pl.local); err != nil {
			return nil, err // base を進めないので、次回の更新で改めて統合される
		}
		if _, err := g.out(ctx, "update-ref", baseRef, tip); err != nil {
			return nil, explainGit(err, "同期情報の記録")
		}
		switch {
		case len(res.Pushed) > 0 && len(res.Pulled) > 0:
			res.Status = "merged"
		case len(res.Pushed) > 0:
			res.Status = "pushed"
		case len(res.Pulled) > 0:
			res.Status = "pulled"
		}
		return res, nil
	}
}

// guard は、送ると困る内容を送信前に止める。
func (w *Work) guard(pl *plan) error {
	for p, b := range pl.push {
		if isText(b) && hasMarkers(b) {
			return fail("markers", "%s に競合の目印（<<<<<<< と >>>>>>>）が残っています。該当箇所を直してから、「Up決定🔥」を押してください。", p)
		}
		if p == w.Tex && len(bytes.TrimSpace(b)) == 0 {
			return fail("empty", "原稿が空のため、GitHub への送信を中止しました。")
		}
		if len(b) > 95<<20 {
			return fail("toobig", "%s が大きすぎるため GitHub に送れません（100MB 制限）。", p)
		}
	}
	return nil
}

func (w *Work) commit(ctx context.Context, g *git, parent string, pl *plan) (string, error) {
	idx := filepath.Join(w.repoDir(), "ktw-index-"+randHex())
	defer os.Remove(idx)
	env := []string{"GIT_INDEX_FILE=" + idx}
	bad := func(err error) (string, error) { return "", explainGit(err, "コミットの作成") }
	if _, err := exec1(ctx, g, env, nil, "read-tree", parent); err != nil {
		return bad(err)
	}
	var info bytes.Buffer
	var names []string
	for p, data := range pl.push {
		sha, err := exec1(ctx, g, nil, data, "hash-object", "-w", "--no-filters", "--stdin")
		if err != nil {
			return bad(err)
		}
		fmt.Fprintf(&info, "%s %s\t%s/%s\x00", pl.mode[p], strings.TrimSpace(string(sha)), w.Directory, p)
		names = append(names, p)
	}
	sort.Strings(names)
	if _, err := exec1(ctx, g, env, info.Bytes(), "update-index", "--add", "-z", "--index-info"); err != nil {
		return bad(err)
	}
	// 他の資料の中身は取得していないため、--missing-ok で存在確認を省く
	tree, err := exec1(ctx, g, env, nil, "write-tree", "--missing-ok")
	if err != nil {
		return bad(err)
	}
	msg := w.Title + ": " + names[0]
	if len(names) > 1 {
		msg += fmt.Sprintf(" ほか%d件", len(names)-1)
	}
	msg += " を更新（KuriTexWork）\n"
	var ident []string
	for _, k := range [][2]string{{"user.name", "NAME=KuriTexWork"}, {"user.email", "EMAIL=kuritexwork@localhost"}} {
		if v, _ := g.out(ctx, "config", k[0]); v == "" {
			ident = append(ident, "GIT_AUTHOR_"+k[1], "GIT_COMMITTER_"+k[1])
		}
	}
	c, err := exec1(ctx, g, ident, []byte(msg), "commit-tree", strings.TrimSpace(string(tree)), "-p", parent, "-F", "-")
	if err != nil {
		return bad(err)
	}
	commit := strings.TrimSpace(string(c))
	// 送信前の最終確認: 変更が対象フォルダーの想定ファイルだけであること
	diff, err := exec1(ctx, g, nil, nil, "diff-tree", "-r", "-z", "--no-renames", "--name-status", "--no-commit-id", parent, commit)
	if err != nil {
		return bad(err)
	}
	f := strings.Split(strings.TrimRight(string(diff), "\x00"), "\x00")
	for i := 0; i+1 < len(f); i += 2 {
		rel, ok := strings.CutPrefix(f[i+1], w.Directory+"/")
		if _, want := pl.push[rel]; !ok || !want || f[i] == "D" {
			return "", fail("guard", "対象外のファイルに変更が及ぶため、送信を中止しました: %s", f[i+1])
		}
	}
	return commit, nil
}

// apply は計画をローカルへ反映する。計画後に変わったファイルは三者統合し、できなければ中止する。
func (w *Work) apply(ctx context.Context, g *git, cs []change) error {
	if len(cs) == 0 {
		return nil
	}
	unlock, err := w.lock("files", 30*time.Second)
	if err != nil {
		return err
	}
	defer unlock()
	r, err := w.root()
	if err != nil {
		return err
	}
	defer r.Close()
	for _, c := range cs {
		cur, err := readIn(r, c.rel)
		if err != nil && !errors.Is(err, os.ErrNotExist) {
			return err
		}
		if err == nil && !bytes.Equal(cur, c.old) {
			if c.data == nil || !isText(cur) || !isText(c.data) {
				return fail("retry", "更新中に %s が変更されました。もう一度お試しください。", c.rel)
			}
			m, clean, err := w.merge3(ctx, g, cur, c.old, c.data)
			if err != nil || !clean {
				return fail("retry", "更新中に %s が変更されました。もう一度お試しください。", c.rel)
			}
			c.data = m
		}
		if cur != nil {
			if t, err := w.withFile(c.rel); err == nil { // .tex は、ふだんの保存と同じ世代の控えへ
				t.backup(cur, true)
			} else if c.data == nil {
				writeFile(filepath.Join(w.dataDir("backups"), "removed", time.Now().Format("20060102-150405"), filepath.FromSlash(c.rel)), cur)
			}
		}
		if c.data == nil {
			err = retry(func() error { return r.Remove(c.rel) })
			if errors.Is(err, os.ErrNotExist) {
				err = nil
			}
		} else {
			err = writeIn(r, c.rel, c.data)
		}
		if err != nil {
			return &AppError{Code: "io", Msg: "ファイルを書き込めません: " + c.rel, Detail: err.Error()}
		}
	}
	return nil
}

func (w *Work) pendingFile() string { return filepath.Join(w.dataDir("conflicts"), "pending.json") }

// saveConflict は双方の内容を別フォルダーに残す。原稿も GitHub も変更しない。
func (w *Work) saveConflict(pl *plan, remote string) error {
	dir := filepath.Join(w.dataDir("conflicts"), time.Now().Format("20060102-150405"))
	for p, s := range pl.sides {
		for i, side := range []string{"このPCの内容", "前回の同期時", "GitHubの内容"} {
			if s[i] == nil {
				continue
			}
			if err := writeFile(filepath.Join(dir, side, filepath.FromSlash(p)), s[i]); err != nil {
				return &AppError{Code: "io", Msg: "競合した内容を退避できませんでした。原稿も GitHub も変更していません。", Detail: err.Error()}
			}
		}
	}
	b, _ := json.Marshal(pending{remote, dir})
	return writeFile(w.pendingFile(), b)
}

// resolve は利用者の選択（mine / theirs / both）に従って競合を解消する。送信はしない。
func (w *Work) resolve(ctx context.Context, choice string) error {
	if choice != "mine" && choice != "theirs" && choice != "both" {
		return fail("badargs", "選択が正しくありません。")
	}
	unlock, err := w.lock("sync", 200*time.Millisecond)
	if err != nil {
		return err
	}
	defer unlock()
	b, err := os.ReadFile(w.pendingFile())
	var p pending
	if err != nil || json.Unmarshal(b, &p) != nil {
		return fail("nopending", "処理待ちの競合はありません。")
	}
	g, err := w.openRepo(ctx)
	if err != nil {
		return err
	}
	pl, err := w.makePlan(ctx, g, baseRef, p.Remote, choice)
	if err != nil {
		return err
	}
	if err := w.apply(ctx, g, pl.local); err != nil {
		return err
	}
	if _, err := g.out(ctx, "update-ref", baseRef, p.Remote); err != nil {
		return explainGit(err, "同期情報の記録")
	}
	os.Remove(w.pendingFile())
	return nil
}
