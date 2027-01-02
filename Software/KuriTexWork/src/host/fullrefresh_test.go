package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// PC 側の2つの clone と、GitHub の代役を作る。other は別の PC に見立てた clone。
func cloneFixture(t *testing.T) (h *Home, pc, other string) {
	base := filepath.Join(t.TempDir(), "栗山 貴之 のPC")
	gh := filepath.Join(base, "gh", "growupkuriyama-hub")
	h, pc, other = &Home{filepath.Join(base, "KuriTexWork")}, filepath.Join(base, "Documents", "GitHub"), filepath.Join(base, "other")
	for _, d := range []string{gh, pc, other} {
		must(t, os.MkdirAll(d, 0o755))
	}
	put(t, h.path("config", "contents.json"), `{"contents":[]}`)
	put(t, filepath.Join(base, "gitconfig"), "[user]\n name=T\n email=t@example.com\n[init]\n defaultBranch=main\n[url \"file://"+filepath.ToSlash(filepath.Join(base, "gh"))+"/\"]\n insteadOf=https://github.com/\n")
	t.Setenv("GIT_CONFIG_GLOBAL", filepath.Join(base, "gitconfig"))
	t.Setenv("GIT_CONFIG_NOSYSTEM", "1")
	for _, n := range cloneNames {
		url := "https://github.com/growupkuriyama-hub/" + n + ".git"
		sh(t, base, "git", "init", "-q", "--bare", filepath.Join(gh, n+".git"))
		sh(t, other, "git", "clone", "-q", url)
		otherCommit(t, filepath.Join(other, n), map[string]string{"原稿.tex": "v1\n", "b.tex": "b1\n"})
		sh(t, pc, "git", "clone", "-q", url)
	}
	old := clonesDir
	clonesDir = func() (string, error) { return pc, nil }
	t.Cleanup(func() { clonesDir = old })
	return
}

func otherCommit(t *testing.T, dir string, files map[string]string) {
	for n, s := range files {
		put(t, filepath.Join(dir, n), s)
	}
	sh(t, dir, "git", "add", "-A")
	sh(t, dir, "git", "commit", "-qm", "x")
	sh(t, dir, "git", "push", "-q", "origin", "HEAD:main")
}

func slurp(t *testing.T, p ...string) string {
	b, err := os.ReadFile(filepath.Join(p...))
	must(t, err)
	return string(b)
}

func TestFullRefresh(t *testing.T) {
	h, pc, other := cloneFixture(t)
	res, err := h.fullRefresh(bg, quiet)
	must(t, err)
	plan := res.Clones
	if !plan[0].Latest || !plan[1].Latest {
		t.Fatalf("最新のはず: %+v", plan)
	}
	P, R := filepath.Join(pc, "Papers"), filepath.Join(pc, "Research-Library")
	otherCommit(t, filepath.Join(other, "Papers"), map[string]string{"原稿.tex": "v2\n", "new.tex": "github\n"})
	// Papers: 未コミットの変更、未登録の同名ファイル、無関係な未登録ファイル。Research-Library: 別ブランチの未送信コミット
	sh(t, filepath.Join(other, "Papers"), "git", "push", "-q", "origin", "HEAD:refs/heads/ai/work", "HEAD:refs/tags/t1")
	put(t, filepath.Join(P, "原稿.tex"), "手元\n")
	put(t, filepath.Join(P, "new.tex"), "手元の新規\n")
	put(t, filepath.Join(P, "memo.txt"), "メモ\n")
	sh(t, R, "git", "switch", "-qc", "work")
	put(t, filepath.Join(R, "b.tex"), "local\n")
	sh(t, R, "git", "commit", "-qam", "local")

	res, err = h.fullRefresh(bg, quiet)
	must(t, err)
	plan = res.Clones
	if s := sh(t, P, "git", "for-each-ref", "--format=%(refname)"); strings.Contains(s, "ai/work") || strings.Contains(s, "tags/") {
		t.Fatal("main 以外を取得した: " + s)
	}
	p, r := plan[0], plan[1]
	if p.Incoming != 1 || p.Branch != "main" || strings.Join(p.Dirty, ",") != "原稿.tex" || strings.Join(p.Overwrite, ",") != "new.tex" || p.Unpushed != 0 || p.Latest {
		t.Fatalf("Papers: %+v", p)
	}
	if r.Branch != "work" || r.Unpushed != 1 || len(r.Dirty) != 0 || r.Latest {
		t.Fatalf("Research-Library: %+v", r)
	}
	if slurp(t, P, "原稿.tex") != "v2\n" || slurp(t, P, "new.tex") != "github\n" || slurp(t, P, "b.tex") != "b1\n" || slurp(t, R, "b.tex") != "b1\n" {
		t.Fatal("最新版になっていない")
	}
	if slurp(t, P, "memo.txt") != "メモ\n" {
		t.Fatal("対象外のファイルに触れた")
	}
	for _, n := range cloneNames {
		if sh(t, filepath.Join(pc, n), "git", "rev-parse", "HEAD") != sh(t, filepath.Join(other, n), "git", "rev-parse", "HEAD") {
			t.Fatal(n + " が GitHub と違う")
		}
	}
	res, err = h.fullRefresh(bg, quiet)
	must(t, err)
	plan = res.Clones
	if !plan[0].Latest || !plan[1].Latest {
		t.Fatalf("最新のはず: %+v", plan)
	}
}

// 原稿（works/）も、差分のある作品だけ GitHub の内容になる
func TestFullRefreshWorks(t *testing.T) {
	h, _, other := cloneFixture(t)
	P, R := filepath.Join(other, "Papers"), filepath.Join(other, "Research-Library")
	otherCommit(t, P, map[string]string{"a/main.tex": "a1\n\nx\n", "a/fig.txt": "f1\n", "a/old.txt": "o\n", "b/main.tex": "b1\n", "c/main.tex": "c1\n"})
	otherCommit(t, R, map[string]string{"d/main.tex": "d1\n", "e/main.tex": "e1\n"})
	put(t, h.path("config", "contents.json"), `{"contents":[
{"id":"a","title":"A","repository":"growupkuriyama-hub/Papers","directory":"a"},{"id":"b","title":"B","repository":"growupkuriyama-hub/Papers","directory":"b"},
{"id":"c","title":"C","repository":"growupkuriyama-hub/Papers","directory":"c"},{"id":"d","title":"D","repository":"growupkuriyama-hub/Research-Library","directory":"d"},
{"id":"e","title":"E","repository":"growupkuriyama-hub/Research-Library","directory":"e"}]}`)
	for _, id := range []string{"a", "b", "d", "e"} { // c は未取得のまま
		w, err := h.work(id)
		must(t, err)
		must(t, w.fetchInitial(bg, quiet))
	}
	W := func(p ...string) string { return h.path(append([]string{"works"}, p...)...) }
	run := func() string {
		t.Helper()
		r, err := h.fullRefresh(bg, quiet)
		must(t, err)
		s := ""
		for _, w := range r.Works {
			s += fmt.Sprintf("%s%d%v ", w.ID, w.Lost, w.Error != "")
		}
		return s
	}
	if s := run(); s != "" {
		t.Fatal("差分なしのはず: " + s)
	}
	// a: 双方が変更（離れた行なので、Up決定なら統合される）＋図版の変更＋GitHub での削除＋PC だけの新規。b: PC だけ変更。d: GitHub だけ変更。e: GitHub で原稿が消えた
	must(t, os.Remove(filepath.Join(P, "a", "old.txt")))
	otherCommit(t, P, map[string]string{"a/main.tex": "a2\n\nx\n"})
	must(t, os.Remove(filepath.Join(R, "e", "main.tex")))
	otherCommit(t, R, map[string]string{"d/main.tex": "d2\n", "e/other.tex": "x"})
	put(t, W("a", "main.tex"), "a1\n\nmine\n")
	put(t, W("a", "fig.txt"), "myfig\n")
	put(t, W("a", "new.tex"), "new\n")
	put(t, W("b", "main.tex"), "mine\n")
	heads := sh(t, P, "git", "ls-remote", "origin") + sh(t, R, "git", "ls-remote", "origin")
	if s := run(); s != "a2false b1false d0false e0true " {
		t.Fatal(s)
	}
	for p, want := range map[string]string{W("a", "main.tex"): "a2\n\nx\n", W("a", "fig.txt"): "f1\n", W("a", "new.tex"): "new\n", W("b", "main.tex"): "b1\n", W("d", "main.tex"): "d2\n", W("e", "main.tex"): "e1\n"} {
		if got := slurp(t, p); got != want {
			t.Errorf("%s: %q", p, got)
		}
	}
	if _, err := os.Stat(W("a", "old.txt")); err == nil {
		t.Error("GitHub で消えたファイルが残った")
	}
	if _, err := os.Stat(W("c")); err == nil {
		t.Error("未取得の作品を取得した")
	}
	saved := ""
	for _, p := range []string{"a/上書き前/*/main.tex", "a/上書き前/*/fig.txt", "b/上書き前/*/main.tex"} {
		m, _ := filepath.Glob(h.path("data", "backups", filepath.FromSlash(p)))
		if len(m) != 1 {
			t.Fatal(p, m)
		}
		saved += slurp(t, m[0])
	}
	if saved != "a1\n\nmine\nmyfig\nmine\n" {
		t.Errorf("控え: %q", saved)
	}
	if heads != sh(t, P, "git", "ls-remote", "origin")+sh(t, R, "git", "ls-remote", "origin") {
		t.Error("GitHub に送信した")
	}
	if s := run(); s != "e0true " {
		t.Fatal("2回目: " + s)
	}
	// 同期情報が最新になっているので、次の「Up決定🔥」は自分の変更だけを送る
	w, _ := h.work("b")
	put(t, W("b", "main.tex"), "next\n")
	r, err := w.update(bg, quiet)
	must(t, err)
	if r.Status != "pushed" || len(r.Pushed) != 1 {
		t.Fatalf("%+v", r)
	}
}

func TestFullRefreshRefusals(t *testing.T) {
	h, pc, _ := cloneFixture(t)
	P, R := filepath.Join(pc, "Papers"), filepath.Join(pc, "Research-Library")
	fr := func() error { _, err := h.fullRefresh(bg, quiet); return err }
	sh(t, R, "git", "remote", "set-url", "origin", "https://github.com/someone/Research-Library.git")
	if err := fr(); code(err) != "noclone" {
		t.Fatal(err)
	}
	sh(t, R, "git", "remote", "set-url", "origin", "https://github.com/growupkuriyama-hub/Research-Library.git")
	// ほかのアプリが git を使用中
	put(t, filepath.Join(P, "b.tex"), "x\n")
	put(t, filepath.Join(P, ".git", "index.lock"), "")
	if err := fr(); code(err) != "git" || slurp(t, P, "b.tex") != "x\n" {
		t.Fatal(err)
	}
	must(t, os.RemoveAll(R))
	if err := fr(); code(err) != "noclone" {
		t.Fatal(err)
	}
	for u, want := range map[string]bool{
		"https://github.com/growupkuriyama-hub/papers": true, "https://x@github.com/growupkuriyama-hub/Papers.git": true, "git@github.com:growupkuriyama-hub/Papers.git": true,
		"https://github.com/growupkuriyama-hub/Papers2": false, "https://evil.com/github.com/growupkuriyama-hub/Papers": false,
	} {
		if cloneURLOK(u, "Papers") != want {
			t.Fatal(u)
		}
	}
}
