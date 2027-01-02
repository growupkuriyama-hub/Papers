package main

// バージョン更新。利用者がボタンを押したときだけ、決められた GitHub の場所から新しい版を取り込む。
// 取得 → 全ファイルの照合 → 新しい補助プログラムの試運転 → 入れ替え の順に行い、途中で失敗したら元へ戻す。
// 原稿（works）・作品設定（config）・バックアップには触れない。

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strconv"
	"strings"
	"time"
)

// 取得元はプログラムに固定し、画面側や設定ファイルからは変えられない
const (
	upgradeRepo   = "growupkuriyama-hub/Papers"
	upgradeBranch = "main"
	upgradeDir    = "Software/KuriTexWork"
	hostExe       = "kuritexwork-host" + exeExt
	hostInRepo    = "native-host/bin/" + hostExe
)

type release struct {
	Version string            `json:"version"`
	Notes   []string          `json:"notes"`
	Files   map[string]string `json:"files"` // 相対パス → SHA-256
}

type upgradeInfo struct {
	Current string   `json:"current"`
	Latest  string   `json:"latest"`
	Newer   bool     `json:"newer"`
	Notes   []string `json:"notes"`
	// 作品一覧（config/contents.json）の違い。版が同じでも、一覧だけを取り込める
	Contents string   `json:"contents"` // 取り込む一覧の照合値。違いが無ければ空
	Works    []string `json:"works"`    // 「追加: 〇〇」など
}

func newerVersion(a, b string) bool {
	x, y := strings.Split(a, "."), strings.Split(b, ".")
	for i := 0; i < max(len(x), len(y)); i++ {
		n, m := 0, 0
		if i < len(x) {
			n, _ = strconv.Atoi(x[i])
		}
		if i < len(y) {
			m, _ = strconv.Atoi(y[i])
		}
		if n != m {
			return n > m
		}
	}
	return false
}

type upgradeSource struct {
	g    *git
	tree map[string]entry
}

func (h *Home) openUpgrade(ctx context.Context) (*upgradeSource, error) {
	c, err := h.loadConfig()
	if err != nil {
		c = &Config{} // 作品設定に誤りがあっても、版の更新はできるようにする
	}
	w := &Work{Content: Content{ID: "_upgrade", Repository: upgradeRepo, Branch: upgradeBranch, Directory: upgradeDir}, home: h, conf: c}
	fresh := false
	if _, err := os.Stat(filepath.Join(w.repoDir(), "HEAD")); err != nil {
		fresh = true
		if err := os.MkdirAll(w.repoDir(), 0o755); err != nil {
			return nil, err
		}
	}
	g, err := w.git(w.repoDir())
	if err != nil {
		return nil, err
	}
	if fresh {
		if err := w.initRepo(ctx, g); err != nil {
			os.RemoveAll(w.repoDir())
			return nil, err
		}
	}
	if err := w.fetch(ctx, g); err != nil {
		return nil, err
	}
	t, err := w.tree(ctx, g, w.remoteRef())
	if err != nil {
		return nil, err
	}
	return &upgradeSource{g, t}, nil
}

func (u *upgradeSource) read(ctx context.Context, names ...string) (map[string][]byte, error) {
	var shas []string
	seen := map[string]bool{}
	for _, n := range names {
		e, ok := u.tree[n]
		if !ok {
			return nil, fail("upgrade", "GitHub に置かれた新しい版が不完全です（%s がありません）。今の版をそのまま使います。", n)
		}
		if !seen[e.sha] {
			seen[e.sha] = true
			shas = append(shas, e.sha)
		}
	}
	if err := fetchBlobs(ctx, u.g, shas); err != nil {
		return nil, err
	}
	m, err := readBlobs(ctx, u.g, shas)
	if err != nil {
		return nil, err
	}
	out := map[string][]byte{}
	for _, n := range names {
		out[n] = m[u.tree[n].sha]
	}
	return out, nil
}

type manifestInfo struct {
	Version string `json:"version"`
	Key     string `json:"key"`
}

// release は GitHub に登録された正式版の情報。release.json を作り直すまでは、
// ソースだけが先に進んでいても新しい版とは扱わない。
func (u *upgradeSource) release(ctx context.Context) (*release, error) {
	if _, ok := u.tree["release.json"]; !ok {
		return nil, fail("norelease", "GitHub に正式版がまだ登録されていません（release.json がありません）。")
	}
	f, err := u.read(ctx, "release.json")
	if err != nil {
		return nil, err
	}
	var r release
	if json.Unmarshal(f["release.json"], &r) != nil || r.Version == "" {
		return nil, fail("upgrade", "GitHub に登録された正式版の情報（release.json）を読めません。")
	}
	return &r, nil
}

func (h *Home) upgradeCheck(ctx context.Context) (*upgradeInfo, error) {
	unlock, err := (&Work{Content: Content{ID: "_upgrade"}, home: h}).lock("sync", 200*time.Millisecond)
	if err != nil {
		return nil, fail("busy", "別のタブでバージョン更新中です。")
	}
	defer unlock()
	u, err := h.openUpgrade(ctx)
	if err != nil {
		return nil, err
	}
	r, err := u.release(ctx)
	if err != nil {
		return nil, err
	}
	info := &upgradeInfo{Current: version, Latest: r.Version, Newer: newerVersion(r.Version, version), Notes: append([]string{}, r.Notes...), Works: []string{}}
	b, next, err := u.contents(ctx)
	if err != nil {
		return nil, err
	}
	var old []Content
	var oldGroups [][]string
	if c, err := readConfig(h.path("extension", "contents.json")); err == nil {
		old = c.Contents
		oldGroups = c.Groups
	}
	info.Works = diffContents(old, next.Contents)
	if !reflect.DeepEqual(oldGroups, next.Groups) {
		info.Works = append(info.Works, "作品分類の名前・順番の変更")
	}
	if len(info.Works) > 0 {
		info.Contents = hashOf(b)
	}
	return info, nil
}

// contents は GitHub 上の作品一覧（正本）を読む。誤りが1件でもあれば取り込まない。
func (u *upgradeSource) contents(ctx context.Context) ([]byte, *Config, error) {
	f, err := u.read(ctx, "config/contents.json")
	if err != nil {
		return nil, nil, err
	}
	b := f["config/contents.json"]
	c, err := parseConfig(b, "GitHub の config/contents.json")
	if err != nil {
		return nil, nil, err
	}
	if len(c.Problems) > 0 || len(c.Contents) == 0 {
		return nil, nil, &AppError{Code: "upgrade", Msg: "GitHub の作品一覧に誤りがあるため、取り込みを中止しました。今の一覧をそのまま使います。", Detail: strings.Join(c.Problems, "\n")}
	}
	return b, c, nil
}

func diffContents(old, next []Content) []string {
	out := []string{}
	was := map[string]Content{}
	for _, x := range old {
		was[x.ID] = x
	}
	for _, x := range next {
		if o, ok := was[x.ID]; !ok {
			out = append(out, "追加: "+x.Title)
		} else if o != x {
			out = append(out, "設定の変更: "+x.Title)
		}
		delete(was, x.ID)
	}
	for _, x := range old {
		if _, ok := was[x.ID]; ok {
			out = append(out, "一覧から外す: "+x.Title+"（原稿はこのPCに残ります）")
		}
	}
	return out
}

// upgradeContents は作品一覧だけを取り込む。プログラムも原稿も変えない。
func (h *Home) upgradeContents(ctx context.Context, want string) error {
	unlock, err := (&Work{Content: Content{ID: "_upgrade"}, home: h}).lock("sync", 200*time.Millisecond)
	if err != nil {
		return fail("busy", "別のタブでバージョン更新中です。")
	}
	defer unlock()
	u, err := h.openUpgrade(ctx)
	if err != nil {
		return err
	}
	b, _, err := u.contents(ctx)
	if err != nil {
		return err
	}
	if hashOf(b) != want {
		return fail("upgrade", "GitHub の作品一覧が確認時から変わりました。もう一度「バージョン更新」を押してください。")
	}
	return writeFile(h.path("extension", "contents.json"), b)
}

func (h *Home) upgrade(ctx context.Context, want string, progress func(string)) error {
	unlock, err := (&Work{Content: Content{ID: "_upgrade"}, home: h}).lock("sync", 200*time.Millisecond)
	if err != nil {
		return fail("busy", "別のタブでバージョン更新中です。")
	}
	defer unlock()
	progress("新しい版を取得しています")
	u, err := h.openUpgrade(ctx)
	if err != nil {
		return err
	}
	rel, err := u.release(ctx)
	if err != nil {
		return err
	}
	if rel.Version != want || !newerVersion(rel.Version, version) {
		return fail("upgrade", "GitHub の正式版が確認時から変わりました。もう一度「バージョン更新」を押してください。")
	}
	var names []string
	for n := range rel.Files {
		if !safeRel(n) || (!strings.HasPrefix(n, "extension/") && !strings.HasPrefix(n, "native-host/bin/")) {
			return fail("upgrade", "新しい版の一覧に想定外のファイルがあるため、更新を中止しました: %s", n)
		}
		if strings.HasPrefix(n, "extension/") || n == hostInRepo {
			names = append(names, n)
		}
	}
	for _, n := range []string{hostInRepo, "extension/manifest.json", "extension/editor.html", "extension/app.js", "extension/background.js"} {
		if rel.Files[n] == "" {
			return fail("upgrade", "新しい版の一覧に %s がないため、更新を中止しました。", n)
		}
	}
	files, err := u.read(ctx, names...)
	if err != nil {
		return err
	}
	progress("内容を確認しています")
	for n, b := range files {
		if hashOf(b) != rel.Files[n] {
			return fail("upgrade", "GitHub に置かれた %s が、配布時の内容と一致しません（置き忘れか、途中で変換された可能性があります）。今の版をそのまま使います。", n)
		}
	}
	// 鍵が変わると拡張機能の ID が変わり、ブックマークも補助プログラムとの接続も切れる
	var m, cur manifestInfo
	if b, err := os.ReadFile(h.path("extension", "manifest.json")); err != nil || json.Unmarshal(b, &cur) != nil {
		return fail("upgrade", "インストール済みの拡張機能を確認できません: %s", h.path("extension"))
	}
	if json.Unmarshal(files["extension/manifest.json"], &m) != nil || m.Version != rel.Version {
		return fail("upgrade", "正式版の情報と拡張機能の版が一致しないため、更新を中止しました。")
	}
	if m.Key != cur.Key {
		return fail("upgrade", "拡張機能の ID が変わる版のため、更新を中止しました。")
	}
	// 作品一覧は、正式版の作成後に直された分も含めて正本の内容を使う
	list, _, err := u.contents(ctx)
	if err != nil {
		return err
	}
	files["extension/contents.json"] = list
	stage := h.path("data", "upgrade")
	os.RemoveAll(stage)
	defer os.RemoveAll(stage)
	newExe := filepath.Join(stage, hostExe)
	if err := writeFile(newExe, files[hostInRepo]); err != nil {
		return err
	}
	os.Chmod(newExe, 0o755)
	tctx, cancel := context.WithTimeout(ctx, 60*time.Second)
	defer cancel()
	cmd := exec.CommandContext(tctx, newExe, "--version")
	hideWindow(cmd)
	if out, err := cmd.Output(); err != nil || strings.TrimSpace(string(out)) != "KuriTexWork host "+rel.Version {
		return &AppError{Code: "upgrade", Msg: "新しい補助プログラムを起動できないため、更新を中止しました。今の版をそのまま使います。", Detail: fmt.Sprint(err, " ", string(out))}
	}

	// 元に戻せるよう、今の版を写しておく
	if err := h.keepPrevious(); err != nil {
		return &AppError{Code: "upgrade", Msg: "今の版を控えられないため、更新を中止しました。", Detail: err.Error()}
	}
	progress("入れ替えています")
	ext := map[string][]byte{}
	for n, b := range files {
		if rel, ok := strings.CutPrefix(n, "extension/"); ok {
			ext[rel] = b
		}
	}
	restoreExe, err := h.swapHost(newExe)
	if err != nil {
		return &AppError{Code: "upgrade", Msg: "補助プログラムを入れ替えられませんでした。今の版をそのまま使います。", Detail: err.Error()}
	}
	if err := h.writeExtension(ext); err != nil {
		restoreExe()
		back := readTree(h.path("data", "previous-version", "extension"))
		if e := h.writeExtension(back); e != nil {
			return &AppError{Code: "upgrade", Msg: "更新に失敗し、元の版にも戻せませんでした。配布 ZIP の install.bat を実行してください。原稿は無事です。", Detail: err.Error() + "\n" + e.Error()}
		}
		return &AppError{Code: "upgrade", Msg: "更新に失敗したため、元の版に戻しました。", Detail: err.Error()}
	}
	return nil
}

func readTree(dir string) map[string][]byte {
	m := map[string][]byte{}
	filepath.WalkDir(dir, func(p string, d fs.DirEntry, e error) error {
		if e == nil && !d.IsDir() {
			if b, err := os.ReadFile(p); err == nil {
				r, _ := filepath.Rel(dir, p)
				m[filepath.ToSlash(r)] = b
			}
		}
		return nil
	})
	return m
}

// keepPrevious は今の版一式を data/previous-version に写し、復元用の bat を置く。
func (h *Home) keepPrevious() error {
	old := h.path("data", "previous-version")
	if err := os.RemoveAll(old); err != nil {
		return err
	}
	if err := os.CopyFS(filepath.Join(old, "extension"), os.DirFS(h.path("extension"))); err != nil {
		return err
	}
	b, err := os.ReadFile(h.path("app", hostExe))
	if err != nil {
		return err
	}
	if err := writeFile(filepath.Join(old, hostExe), b); err != nil {
		return err
	}
	if err := os.Chmod(filepath.Join(old, hostExe), 0o755); err != nil {
		return err
	}
	return writeFile(h.path("restore-previous.bat"), []byte("@echo off\r\nchcp 65001 >nul\r\n\"%~dp0data\\previous-version\\kuritexwork-host.exe\" --restore\r\npause\r\n"))
}

// restorePrevious は、更新後の版に不具合があったときに利用者が実行する（restore-previous.bat）。
func restorePrevious() error {
	exe, err := os.Executable()
	if err != nil {
		return err
	}
	old := filepath.Dir(exe)
	if filepath.Base(old) != "previous-version" {
		return errors.New("restore-previous.bat から実行してください。")
	}
	h := &Home{filepath.Dir(filepath.Dir(old))}
	files := readTree(filepath.Join(old, "extension"))
	if files["manifest.json"] == nil {
		return errors.New("控えてある旧版が見つかりません。")
	}
	b, err := os.ReadFile(exe)
	if err != nil {
		return err
	}
	tmp := h.path("data", hostExe+".restore")
	if err := writeFile(tmp, b); err != nil {
		return err
	}
	os.Chmod(tmp, 0o755)
	undo, err := h.swapHost(tmp)
	if err != nil {
		return fmt.Errorf("補助プログラムを戻せませんでした。Chrome を終了してからやり直してください: %w", err)
	}
	if err := h.writeExtension(files); err != nil {
		undo()
		return fmt.Errorf("拡張機能を戻せませんでした。Chrome を終了してからやり直してください: %w", err)
	}
	fmt.Println("KuriTexWork を " + version + " に戻しました。原稿・設定はそのままです。")
	fmt.Println("chrome://extensions を開き、KuriTexWork の丸い矢印（再読み込み）を押してください。")
	return nil
}

// swapHost は実行中の自分自身を改名で退避し、新しい exe に置き換える（Windows でも改名は可能）。
func (h *Home) swapHost(src string) (restore func(), err error) {
	dst := h.path("app", hostExe)
	old := dst + ".old-" + randHex()
	if err := retry(func() error { return os.Rename(dst, old) }); err != nil {
		return nil, err
	}
	restore = func() {
		os.Remove(dst)
		retry(func() error { return os.Rename(old, dst) })
	}
	if err := retry(func() error { return os.Rename(src, dst) }); err != nil {
		restore()
		return nil, err
	}
	return restore, nil
}

func (h *Home) cleanOldHost() {
	list, _ := os.ReadDir(h.path("app"))
	for _, e := range list {
		if strings.HasPrefix(e.Name(), hostExe+".old") {
			os.Remove(h.path("app", e.Name())) // 使用中なら次回
		}
	}
}

func (h *Home) writeExtension(files map[string][]byte) error {
	r, err := os.OpenRoot(h.path("extension"))
	if err != nil {
		return err
	}
	defer r.Close()
	for n, b := range files {
		if err := writeIn(r, n, b); err != nil {
			return fmt.Errorf("%s: %w", n, err)
		}
	}
	return fs.WalkDir(r.FS(), ".", func(p string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		if _, ok := files[p]; !ok {
			if err := retry(func() error { return r.Remove(p) }); err != nil && !errors.Is(err, fs.ErrNotExist) {
				return err
			}
		}
		return nil
	})
}
