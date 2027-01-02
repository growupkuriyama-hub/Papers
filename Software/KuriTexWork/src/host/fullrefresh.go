package main

// 全刷新。次の2つを、まとめて GitHub の最新版にする。
//   1. %USERPROFILE%\Documents\GitHub にある Papers と Research-Library
//   2. KuriTexWork の原稿（works/ に取得済みの全作品。1.9.0）
//
// 1 は次の PowerShell と同じ操作で、対象のフォルダー・リポジトリ・ブランチは固定（引数では変えられない）。
//
//	git fetch --no-tags origin main
//	git reset --hard origin/main
//
// PowerShell と同じく確認は取らず、失われたものの件数を結果で知らせる。送信はしない。
// 2 は統合せずに上書きする。GitHub に送っていない変更は、上書きの前に data/backups/<id>/上書き前/ へ控える。

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"time"
)

const cloneTarget = "refs/remotes/origin/main"

var cloneNames = []string{"Papers", "Research-Library"}

// 上書きする直前の状態。失われるもの（Dirty・Unpushed・Overwrite）を結果に出す
type cloneState struct {
	Name      string   `json:"name"`
	Branch    string   `json:"branch"`    // 空なら detached HEAD
	Incoming  int      `json:"incoming"`  // 取り込むコミット数
	Unpushed  int      `json:"unpushed"`  // GitHub のどこにも無いコミット数
	Dirty     []string `json:"dirty"`     // 未コミットの変更
	Overwrite []string `json:"overwrite"` // 未登録のまま置かれ、GitHub 側の同名ファイルで上書きされるもの
	Latest    bool     `json:"latest"`    // 何もする必要がない
}

var clonesDir = func() (string, error) {
	d, err := os.UserHomeDir()
	return filepath.Join(d, "Documents", "GitHub"), err
}

func cloneURLOK(url, name string) bool {
	return regexp.MustCompile(`(?i)^(https://([^/@]+@)?github\.com/|git@github\.com:|ssh://git@github\.com/)growupkuriyama-hub/` + regexp.QuoteMeta(name) + `(\.git)?/?$`).MatchString(url)
}

// openClone は、想定したリポジトリの作業フォルダーそのものであることを確かめる。
func (h *Home) openClone(ctx context.Context, conf *Config, dir, name string) (*git, error) {
	p := filepath.Join(dir, name)
	if _, err := os.Stat(filepath.Join(p, ".git")); err != nil {
		return nil, fail("noclone", "GitHub のフォルダーが見つかりません: %s", p)
	}
	g, err := h.newGit(conf, "")
	if err != nil {
		return nil, err
	}
	g.extra = append([]string{"-C", p}, g.extra...)
	url, err := g.out(ctx, "config", "--get", "remote.origin.url")
	if err != nil || !cloneURLOK(url, name) {
		return nil, &AppError{Code: "noclone", Msg: "接続先が growupkuriyama-hub/" + name + " ではないため、中止しました: " + p, Detail: url}
	}
	return g, nil
}

func splitZ(b []byte) []string { // 空でも null ではなく [] を返す
	return append([]string{}, strings.FieldsFunc(string(b), func(r rune) bool { return r == 0 })...)
}

func inspectClone(ctx context.Context, g *git, dir, name string) (cloneState, error) {
	c := cloneState{Name: name}
	wrap := func(err error) (cloneState, error) { return c, explainGit(err, name+" の状態の確認") }
	head, err := g.out(ctx, "rev-parse", "HEAD")
	if err != nil {
		return wrap(err)
	}
	target, err := g.out(ctx, "rev-parse", cloneTarget)
	if err != nil {
		return wrap(err)
	}
	c.Branch, _ = g.out(ctx, "symbolic-ref", "--quiet", "--short", "HEAD")
	for _, x := range []struct {
		n    *int
		args []string
	}{{&c.Incoming, []string{"HEAD.." + cloneTarget}}, {&c.Unpushed, []string{"HEAD", "--not", "--remotes=origin"}}} {
		s, err := g.out(ctx, append([]string{"rev-list", "--count"}, x.args...)...)
		if err != nil {
			return wrap(err)
		}
		fmt.Sscan(s, x.n)
	}
	b, err := exec1(ctx, g, nil, nil, "diff", "--name-only", "--no-renames", "-z", "HEAD", "--")
	if err != nil {
		return wrap(err)
	}
	c.Dirty = splitZ(b)
	dirty := map[string]bool{}
	for _, f := range c.Dirty {
		dirty[f] = true
	}
	// reset --hard は、未登録のファイルでも同名のものは黙って上書きする
	b, err = exec1(ctx, g, nil, nil, "diff", "--name-only", "--no-renames", "--diff-filter=A", "-z", "HEAD", cloneTarget, "--")
	if err != nil {
		return wrap(err)
	}
	c.Overwrite = []string{}
	for _, f := range splitZ(b) {
		if _, err := os.Lstat(filepath.Join(dir, name, filepath.FromSlash(f))); err == nil && !dirty[f] {
			c.Overwrite = append(c.Overwrite, f)
		}
	}
	c.Latest = head == target && len(c.Dirty) == 0
	return c, nil
}

// 原稿を最新版にした結果。変更も失敗も無かった作品は含めない
type workState struct {
	ID    string `json:"id"`
	Title string `json:"title"`
	Lost  int    `json:"lost"`  // 上書きした未送信のファイル数（控えあり）
	Error string `json:"error"` // 空でなければ、この作品は変更していない
}

type fullResult struct {
	Clones []cloneState `json:"clones"`
	Works  []workState  `json:"works"`
}

// 上書きした未送信の内容の控え（data/backups/<id>/ の下）
const overwrittenDir = "上書き前"

// unchangedRemote は、作品フォルダーが前回の同期から GitHub で変わっていないことを、取得済みの clone で確かめる。
// 変わっていない作品では通信を省く。分からなければ false。
func (w *Work) unchangedRemote(ctx context.Context, g *git, clones map[string]*git) bool {
	c := clones[strings.ToLower(w.Repository)]
	if c == nil || w.Branch != "main" {
		return false
	}
	now, err1 := c.out(ctx, "rev-parse", "--verify", "--quiet", cloneTarget+":"+w.Directory)
	old, err2 := g.out(ctx, "rev-parse", "--verify", "--quiet", baseRef+":"+w.Directory)
	return err1 == nil && err2 == nil && now != "" && now == old
}

// overwrite は、作品を GitHub の内容にする（リフレッシュと全刷新）。送信はしない。
// pulled は書き換えたファイル、lost はそのうち未送信の変更を控えた数。
func (w *Work) overwrite(ctx context.Context, clones map[string]*git) (pulled []string, lost int, err error) {
	unlock, err := w.lock("sync", 5*time.Second)
	if err != nil {
		return nil, 0, err
	}
	defer unlock()
	g, err := w.openRepo(ctx)
	if err != nil {
		return nil, 0, err
	}
	remote := baseRef
	if !w.unchangedRemote(ctx, g, clones) {
		if err := w.fetch(ctx, g); err != nil {
			return nil, 0, err
		}
		remote = w.remoteRef()
	}
	if remote, err = g.out(ctx, "rev-parse", remote); err != nil {
		return nil, 0, explainGit(err, "最新状態の確認")
	}
	rt, err := w.tree(ctx, g, remote)
	if err != nil {
		return nil, 0, err
	}
	if _, ok := rt[w.Tex]; !ok {
		return nil, 0, fail("notfound", "GitHub に原稿が見つかりません: %s/%s", w.Directory, w.Tex)
	}
	bt, err := w.tree(ctx, g, baseRef)
	if err != nil {
		return nil, 0, err
	}
	pl, err := w.makePlan(ctx, g, baseRef, remote, overwriteAll)
	if err != nil {
		return nil, 0, err
	}
	dir := filepath.Join(w.dataDir("backups"), overwrittenDir, time.Now().Format("20060102-150405.000"))
	for _, c := range pl.local {
		pulled = append(pulled, c.rel)
		if c.old == nil || blobSHA(c.old) == bt[c.rel].sha {
			continue // GitHub にある（あった）内容なので、失われない
		}
		if err := writeFile(filepath.Join(dir, filepath.FromSlash(c.rel)), c.old); err != nil {
			return nil, 0, &AppError{Code: "io", Msg: "未送信の変更を控えられないため、上書きしませんでした。", Detail: err.Error()}
		}
		lost++
	}
	if err := w.apply(ctx, g, pl.local); err != nil {
		return nil, 0, err
	}
	if _, err := g.out(ctx, "update-ref", baseRef, remote); err != nil {
		return nil, 0, explainGit(err, "同期情報の記録")
	}
	os.Remove(w.pendingFile()) // 競合は GitHub の内容で決着した
	return pulled, lost, nil
}

func (h *Home) fullRefresh(ctx context.Context, progress func(string)) (*fullResult, error) {
	conf, err := h.loadConfig()
	if err != nil {
		return nil, err
	}
	dir, err := clonesDir()
	if err != nil {
		return nil, err
	}
	// 両方のフォルダーの確認と取得が済むまでは、何も書き換えない
	var gs []*git
	for _, name := range cloneNames {
		g, err := h.openClone(ctx, conf, dir, name)
		if err != nil {
			return nil, err
		}
		gs = append(gs, g)
	}
	for i, name := range cloneNames {
		progress(name + " の最新版を GitHub から取得しています")
		// 使うのは main だけ。作業用のブランチやタグの分は受け取らない
		if _, err := exec1(ctx, gs[i], nil, nil, "fetch", "--quiet", "--no-tags", "origin", "+refs/heads/main:"+cloneTarget); err != nil {
			return nil, explainGit(err, name+" の取得")
		}
	}
	ctx = context.WithoutCancel(ctx) // 途中でタブを閉じても、書き換えを半端に止めない
	var clones []cloneState
	done := ""
	for i, name := range cloneNames {
		c, err := inspectClone(ctx, gs[i], dir, name)
		if err != nil {
			return nil, err
		}
		clones = append(clones, c)
		if c.Latest {
			continue
		}
		progress(name + " を最新版にしています")
		if _, err := exec1(ctx, gs[i], nil, nil, "reset", "--quiet", "--hard", cloneTarget); err != nil {
			return nil, &AppError{Code: "git", Msg: name + " を最新版にできませんでした。" + done + "ほかのアプリ（GitHub Desktop、TeXworks、PDF ビューアーなど）でこのフォルダーのファイルを開いていれば閉じて、もう一度「全刷新」を押してください。", Detail: err.Error()}
		}
		done += name + " は完了しています。"
	}
	res := &fullResult{Clones: clones, Works: []workState{}}
	byRepo := map[string]*git{}
	for i, name := range cloneNames {
		byRepo[strings.ToLower("growupkuriyama-hub/"+name)] = gs[i]
	}
	for i, c := range conf.Contents {
		w := &Work{Content: c, home: h, conf: conf}
		if !w.ready() { // まだ開いていない作品は、最初に開くときに最新版を取得する
			continue
		}
		progress(fmt.Sprintf("原稿を最新版にしています（%d/%d）%s", i+1, len(conf.Contents), w.Title))
		// 1作品の失敗で、ほかの作品を止めない
		pulled, lost, err := w.overwrite(ctx, byRepo)
		s := workState{ID: w.ID, Title: w.Title, Lost: lost}
		if err != nil {
			s.Error = err.Error()
		}
		if len(pulled) > 0 || err != nil {
			res.Works = append(res.Works, s)
		}
	}
	return res, nil
}
