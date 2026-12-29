package main

// 全刷新。%USERPROFILE%\Documents\GitHub にある Papers と Research-Library を、GitHub の main と同じ状態に戻す。
// 次の PowerShell と同じ操作で、対象のフォルダー・リポジトリ・ブランチは固定（引数では変えられない）。
//
//	git fetch origin
//	git reset --hard origin/main
//
// 取得（check）と上書き（run）を分け、間に画面で確認を取る。送信はしない。works/ には触れない。

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"
)

const cloneTarget = "refs/remotes/origin/main"

var cloneNames = []string{"Papers", "Research-Library"}

// 失われるもの（Dirty・Unpushed・Overwrite）を確認画面に出す
type cloneState struct {
	Name      string   `json:"name"`
	Branch    string   `json:"branch"`    // 空なら detached HEAD
	Incoming  int      `json:"incoming"`  // 取り込むコミット数
	Unpushed  int      `json:"unpushed"`  // GitHub のどこにも無いコミット数
	Dirty     []string `json:"dirty"`     // 未コミットの変更
	Overwrite []string `json:"overwrite"` // 未登録のまま置かれ、GitHub 側の同名ファイルで上書きされるもの
	Latest    bool     `json:"latest"`    // 何もする必要がない
}

type fullRefreshPlan struct {
	Folder string       `json:"folder"`
	Clones []cloneState `json:"clones"`
	Token  string       `json:"token"` // 確認した時点の状態。実行時に変わっていたら中止する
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

func inspectClone(ctx context.Context, g *git, dir, name string) (cloneState, string, error) {
	c := cloneState{Name: name}
	wrap := func(err error) (cloneState, string, error) { return c, "", explainGit(err, name+" の状態の確認") }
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
	return c, fmt.Sprintln(name, c.Branch, head, target, strings.Join(c.Dirty, "\x00"), "\x00", strings.Join(c.Overwrite, "\x00")), nil
}

func (h *Home) planFullRefresh(ctx context.Context, fetch bool, progress func(string)) (*fullRefreshPlan, []*git, error) {
	conf, err := h.loadConfig()
	if err != nil {
		return nil, nil, err
	}
	dir, err := clonesDir()
	if err != nil {
		return nil, nil, err
	}
	plan, sum := &fullRefreshPlan{Folder: dir}, sha256.New()
	var gs []*git
	for _, name := range cloneNames { // 両方を確かめてから通信する
		g, err := h.openClone(ctx, conf, dir, name)
		if err != nil {
			return nil, nil, err
		}
		gs = append(gs, g)
	}
	for i, name := range cloneNames {
		if fetch {
			progress(name + " の最新版を GitHub から取得しています")
			if _, err := exec1(ctx, gs[i], nil, nil, "fetch", "--quiet", "origin"); err != nil {
				return nil, nil, explainGit(err, name+" の取得")
			}
		}
		c, state, err := inspectClone(ctx, gs[i], dir, name)
		if err != nil {
			return nil, nil, err
		}
		plan.Clones = append(plan.Clones, c)
		sum.Write([]byte(state))
	}
	plan.Token = hex.EncodeToString(sum.Sum(nil))
	return plan, gs, nil
}

// fullRefresh は、画面で確認した状態のままであるときだけ上書きする。
func (h *Home) fullRefresh(ctx context.Context, token string, progress func(string)) error {
	plan, gs, err := h.planFullRefresh(ctx, false, progress)
	if err != nil {
		return err
	}
	if plan.Token != token {
		return fail("changed", "確認している間に、フォルダーの内容が変わりました。何も変更していません。もう一度「全刷新」を押してください。")
	}
	ctx = context.WithoutCancel(ctx) // 途中でタブを閉じても、書き換えを半端に止めない
	done := ""
	for i, c := range plan.Clones {
		if c.Latest {
			continue
		}
		progress(c.Name + " を最新版にしています")
		if _, err := exec1(ctx, gs[i], nil, nil, "reset", "--quiet", "--hard", cloneTarget); err != nil {
			return &AppError{Code: "git", Msg: c.Name + " を最新版にできませんでした。" + done + "ほかのアプリ（GitHub Desktop、TeXworks、PDF ビューアーなど）でこのフォルダーのファイルを開いていれば閉じて、もう一度「全刷新」を押してください。", Detail: err.Error()}
		}
		done += c.Name + " は完了しています。"
	}
	return nil
}
