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
	"sync"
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
	heads, err := g.out(ctx, "rev-parse", "HEAD", cloneTarget)
	if err != nil {
		return wrap(err)
	}
	head, target, _ := strings.Cut(heads, "\n")
	target = strings.TrimSpace(target)
	same := strings.TrimSpace(head) == target
	c.Branch, _ = g.out(ctx, "symbolic-ref", "--quiet", "--short", "HEAD")
	for _, x := range []struct {
		n    *int
		args []string
	}{{&c.Incoming, []string{"HEAD.." + cloneTarget}}, {&c.Unpushed, []string{"HEAD", "--not", "--remotes=origin"}}} {
		if same { // 取り込むものも未送信のものもない
			break
		}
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
	c.Overwrite = []string{}
	if same {
		c.Latest = len(c.Dirty) == 0
		return c, nil
	}
	// reset --hard は、未登録のファイルでも同名のものは黙って上書きする
	b, err = exec1(ctx, g, nil, nil, "diff", "--name-only", "--no-renames", "--diff-filter=A", "-z", "HEAD", cloneTarget, "--")
	if err != nil {
		return wrap(err)
	}
	for _, f := range splitZ(b) {
		if _, err := os.Lstat(filepath.Join(dir, name, filepath.FromSlash(f))); err == nil && !dirty[f] {
			c.Overwrite = append(c.Overwrite, f)
		}
	}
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

// cloneSource は、最新版を取得し終えた clone。作品の最新版の確認と取り込みに使い、作品ごとの通信を省く。
type cloneSource struct {
	g     *git
	path  string
	files map[string]map[string]entry // 作品の id → main にあるファイル
	same  map[string]bool             // 作品の id → 前回の同期から GitHub で変わっていない
}

// baseCommit は前回の同期のコミット。git を起動せずにファイルから読み、分からなければ空。
func (w *Work) baseCommit() string {
	b, _ := os.ReadFile(filepath.Join(w.repoDir(), filepath.FromSlash(baseRef)))
	s := strings.TrimSpace(string(b))
	if !reSHA.MatchString(s) {
		return ""
	}
	return s
}

var reSHA = regexp.MustCompile(`^[0-9a-f]{40}$`)

// survey は、全作品の最新版のファイル一覧と、前回の同期からの変化の有無を、git 2回で調べる。
// 調べられなかった作品は same が false になり、overwrite が1つずつ確かめる。
func (s *cloneSource) survey(ctx context.Context, ws []*Work) {
	s.files, s.same = map[string]map[string]entry{}, map[string]bool{}
	if len(ws) == 0 {
		return
	}
	args, seen := []string{"ls-tree", "-r", "-z", "--full-tree", cloneTarget, "--"}, map[string]bool{}
	var ask strings.Builder
	for _, w := range ws {
		if !seen[w.Directory] {
			seen[w.Directory] = true
			args = append(args, w.Directory+"/")
		}
		base := w.baseCommit()
		if base == "" {
			base = strings.Repeat("0", 40) // 「missing」と返る
		}
		ask.WriteString(cloneTarget + ":" + w.Directory + "\n" + base + ":" + w.Directory + "\n")
	}
	list, err := exec1(ctx, s.g, nil, nil, args...)
	if err != nil {
		return
	}
	b, err := exec1(ctx, s.g, nil, []byte(ask.String()), "cat-file", "--batch-check=%(objecttype) %(objectname)")
	l := strings.Split(strings.TrimSpace(string(b)), "\n")
	if err != nil || len(l) != 2*len(ws) {
		return
	}
	for i, w := range ws {
		s.files[w.ID] = w.parseTree(list)
		now, old := strings.TrimSpace(l[2*i]), strings.TrimSpace(l[2*i+1])
		s.same[w.ID] = now == old && strings.HasPrefix(now, "tree ")
	}
}

// intact は、手元のファイルがすべて GitHub の最新版と同じことを、git を起動せずに確かめる。分からなければ false。
func (w *Work) intact(src *cloneSource) bool {
	if src == nil || !src.same[w.ID] {
		return false
	}
	files := src.files[w.ID]
	if _, ok := files[w.Tex]; !ok {
		return false
	}
	conf, err := os.ReadFile(filepath.Join(w.repoDir(), "config"))
	if err != nil || !strings.Contains(strings.ReplaceAll(string(conf), "\r", "")+"\n", "url = "+w.remoteURL()+"\n") {
		return false
	}
	r, err := w.root()
	if err != nil {
		return false
	}
	defer r.Close()
	for rel, e := range files {
		if b, err := readIn(r, rel); err != nil || blobSHA(b) != e.sha {
			return false
		}
	}
	return true
}

// fetchFrom は、最新版を GitHub の代わりに PC の clone から取り込む。以後の読み出しにも使う git を返す。できなければ nil。
func (w *Work) fetchFrom(ctx context.Context, g *git, src *cloneSource) *git {
	lg := *g
	lg.extra = append(append([]string{}, g.extra...),
		"-c", "url."+filepath.ToSlash(src.path)+".insteadOf="+w.remoteURL(),
		"-c", "remote.origin.uploadpack=git -c uploadpack.allowFilter=true upload-pack")
	if w.fetchRef(ctx, &lg, cloneTarget) != nil {
		return nil
	}
	return &lg
}

// overwrite は、作品を GitHub の内容にする（リフレッシュと全刷新）。送信はしない。
// src は取得済みの clone（なければ nil で、GitHub から直接取得する）。
// pulled は書き換えたファイル、lost はそのうち未送信の変更を控えた数。
func (w *Work) overwrite(ctx context.Context, src *cloneSource) (pulled []string, lost int, err error) {
	unlock, err := w.lock("sync", 5*time.Second)
	if err != nil {
		return nil, 0, err
	}
	defer unlock()
	if w.intact(src) {
		os.Remove(w.pendingFile())
		return nil, 0, nil
	}
	g, err := w.openRepo(ctx)
	if err != nil {
		return nil, 0, err
	}
	remote := baseRef
	if src == nil || !src.same[w.ID] {
		var lg *git
		if src != nil {
			lg = w.fetchFrom(ctx, g, src)
		}
		if lg != nil {
			g = lg
		} else if err := w.fetch(ctx, g); err != nil {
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

// both は2つの clone の処理を同時に行い、両方が終わってから最初の失敗を返す。
func both(f func(i int) error) error {
	errs := make([]error, len(cloneNames))
	var wg sync.WaitGroup
	for i := range cloneNames {
		wg.Go(func() { errs[i] = f(i) })
	}
	wg.Wait()
	for _, err := range errs {
		if err != nil {
			return err
		}
	}
	return nil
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
	progress(strings.Join(cloneNames, " と ") + " の最新版を GitHub から取得しています")
	if err := both(func(i int) error {
		// 使うのは main だけ。作業用のブランチやタグの分は受け取らない
		if _, err := exec1(ctx, gs[i], nil, nil, "fetch", "--quiet", "--no-tags", "origin", "+refs/heads/main:"+cloneTarget); err != nil {
			return explainGit(err, cloneNames[i]+" の取得")
		}
		return nil
	}); err != nil {
		return nil, err
	}
	ctx = context.WithoutCancel(ctx) // 途中でタブを閉じても、書き換えを半端に止めない
	clones := make([]cloneState, len(cloneNames))
	if err := both(func(i int) (err error) {
		clones[i], err = inspectClone(ctx, gs[i], dir, cloneNames[i])
		return err
	}); err != nil {
		return nil, err
	}
	done := ""
	for i, name := range cloneNames {
		if clones[i].Latest {
			continue
		}
		progress(name + " を最新版にしています")
		if _, err := exec1(ctx, gs[i], nil, nil, "reset", "--quiet", "--hard", cloneTarget); err != nil {
			return nil, &AppError{Code: "git", Msg: name + " を最新版にできませんでした。" + done + "ほかのアプリ（GitHub Desktop、TeXworks、PDF ビューアーなど）でこのフォルダーのファイルを開いていれば閉じて、もう一度「全刷新」を押してください。", Detail: err.Error()}
		}
		done += name + " は完了しています。"
	}
	res := &fullResult{Clones: clones, Works: []workState{}}
	srcs := make([]*cloneSource, len(cloneNames))
	for i, name := range cloneNames {
		srcs[i] = &cloneSource{g: gs[i], path: filepath.Join(dir, name)}
	}
	// まだ開いていない作品は、最初に開くときに最新版を取得する
	var ws []*Work
	var from []*cloneSource
	group := make([][]*Work, len(cloneNames))
	for _, c := range conf.Contents {
		w := &Work{Content: c, home: h, conf: conf}
		if !w.ready() {
			continue
		}
		var src *cloneSource
		for i, name := range cloneNames {
			if w.Branch == "main" && strings.EqualFold(w.Repository, "growupkuriyama-hub/"+name) {
				src = srcs[i]
				group[i] = append(group[i], w)
			}
		}
		ws, from = append(ws, w), append(from, src)
	}
	progress(fmt.Sprintf("原稿を最新版にしています（%d作品）", len(ws)))
	both(func(i int) error { srcs[i].survey(ctx, group[i]); return nil })
	// 1作品の失敗で、ほかの作品を止めない
	states, touched := make([]workState, len(ws)), make([]bool, len(ws))
	one := func(i int) {
		w := ws[i]
		defer func() { // 並列の処理中の異常で、補助プログラムごと止めない
			if p := recover(); p != nil {
				states[i], touched[i] = workState{ID: w.ID, Title: w.Title, Error: fmt.Sprint("内部エラー: ", p)}, true
			}
		}()
		pulled, lost, err := w.overwrite(ctx, from[i])
		states[i] = workState{ID: w.ID, Title: w.Title, Lost: lost}
		if err != nil {
			states[i].Error = err.Error()
		}
		touched[i] = len(pulled) > 0 || err != nil
	}
	var wg sync.WaitGroup
	slots := make(chan struct{}, 4)
	for i := range ws {
		if from[i] != nil {
			wg.Go(func() { slots <- struct{}{}; defer func() { <-slots }(); one(i) })
		}
	}
	wg.Wait()
	for i, w := range ws { // ほかのリポジトリの作品は通信とサインインがあり得るので、1つずつ
		if from[i] == nil {
			progress("原稿を最新版にしています: " + w.Title)
			one(i)
		}
	}
	for i := range ws {
		if touched[i] {
			res.Works = append(res.Works, states[i])
		}
	}
	return res, nil
}
