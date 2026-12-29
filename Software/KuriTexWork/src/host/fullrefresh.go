package main

// 全刷新。%USERPROFILE%\Documents\GitHub にある Papers と Research-Library を、GitHub の main と同じ状態に戻す。
// 次の PowerShell と同じ操作で、対象のフォルダー・リポジトリ・ブランチは固定（引数では変えられない）。
//
//	git fetch origin
//	git reset --hard origin/main
//
// PowerShell と同じく確認は取らず、失われたものの件数を結果で知らせる。送信はしない。works/ には触れない。

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"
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

func (h *Home) fullRefresh(ctx context.Context, progress func(string)) ([]cloneState, error) {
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
		if _, err := exec1(ctx, gs[i], nil, nil, "fetch", "--quiet", "origin"); err != nil {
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
	return clones, nil
}
