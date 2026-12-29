package main

import (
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
	put(t, h.path("works", "kanazawa", "main.tex"), "works")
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
	plan, _, err := h.planFullRefresh(bg, true, quiet)
	must(t, err)
	if !plan.Clones[0].Latest || !plan.Clones[1].Latest {
		t.Fatalf("最新のはず: %+v", plan)
	}
	P, R := filepath.Join(pc, "Papers"), filepath.Join(pc, "Research-Library")
	otherCommit(t, filepath.Join(other, "Papers"), map[string]string{"原稿.tex": "v2\n", "new.tex": "github\n"})
	// Papers: 未コミットの変更、未登録の同名ファイル、無関係な未登録ファイル。Research-Library: 別ブランチの未送信コミット
	put(t, filepath.Join(P, "原稿.tex"), "手元\n")
	put(t, filepath.Join(P, "new.tex"), "手元の新規\n")
	put(t, filepath.Join(P, "memo.txt"), "メモ\n")
	sh(t, R, "git", "switch", "-qc", "work")
	put(t, filepath.Join(R, "b.tex"), "local\n")
	sh(t, R, "git", "commit", "-qam", "local")

	plan, _, err = h.planFullRefresh(bg, true, quiet)
	must(t, err)
	p, r := plan.Clones[0], plan.Clones[1]
	if p.Incoming != 1 || p.Branch != "main" || strings.Join(p.Dirty, ",") != "原稿.tex" || strings.Join(p.Overwrite, ",") != "new.tex" || p.Unpushed != 0 || p.Latest {
		t.Fatalf("Papers: %+v", p)
	}
	if r.Branch != "work" || r.Unpushed != 1 || len(r.Dirty) != 0 || r.Latest {
		t.Fatalf("Research-Library: %+v", r)
	}
	if slurp(t, P, "原稿.tex") != "手元\n" || slurp(t, R, "b.tex") != "local\n" {
		t.Fatal("確認だけで書き換えた")
	}

	// 確認後に状態が変わったら、何もしない
	put(t, filepath.Join(P, "b.tex"), "追加の編集\n")
	if err := h.fullRefresh(bg, plan.Token, quiet); code(err) != "changed" {
		t.Fatal(err)
	}
	if slurp(t, P, "b.tex") != "追加の編集\n" || slurp(t, R, "b.tex") != "local\n" {
		t.Fatal("中止したのに書き換えた")
	}

	plan, _, err = h.planFullRefresh(bg, true, quiet)
	must(t, err)
	must(t, h.fullRefresh(bg, plan.Token, quiet))
	if slurp(t, P, "原稿.tex") != "v2\n" || slurp(t, P, "new.tex") != "github\n" || slurp(t, P, "b.tex") != "b1\n" || slurp(t, R, "b.tex") != "b1\n" {
		t.Fatal("最新版になっていない")
	}
	if slurp(t, P, "memo.txt") != "メモ\n" || slurp(t, h.path("works", "kanazawa", "main.tex")) != "works" {
		t.Fatal("対象外のファイルに触れた")
	}
	for _, n := range cloneNames {
		if sh(t, filepath.Join(pc, n), "git", "rev-parse", "HEAD") != sh(t, filepath.Join(other, n), "git", "rev-parse", "HEAD") {
			t.Fatal(n + " が GitHub と違う")
		}
	}
	plan, _, err = h.planFullRefresh(bg, true, quiet)
	must(t, err)
	if !plan.Clones[0].Latest || !plan.Clones[1].Latest {
		t.Fatalf("最新のはず: %+v", plan)
	}
}

func TestFullRefreshRefusals(t *testing.T) {
	h, pc, _ := cloneFixture(t)
	P, R := filepath.Join(pc, "Papers"), filepath.Join(pc, "Research-Library")
	sh(t, R, "git", "remote", "set-url", "origin", "https://github.com/someone/Research-Library.git")
	if _, _, err := h.planFullRefresh(bg, true, quiet); code(err) != "noclone" {
		t.Fatal(err)
	}
	sh(t, R, "git", "remote", "set-url", "origin", "https://github.com/growupkuriyama-hub/Research-Library.git")
	// ほかのアプリが git を使用中
	put(t, filepath.Join(P, "b.tex"), "x\n")
	plan, _, err := h.planFullRefresh(bg, true, quiet)
	must(t, err)
	put(t, filepath.Join(P, ".git", "index.lock"), "")
	if err := h.fullRefresh(bg, plan.Token, quiet); code(err) != "git" || slurp(t, P, "b.tex") != "x\n" {
		t.Fatal(err)
	}
	must(t, os.RemoveAll(R))
	if _, _, err := h.planFullRefresh(bg, true, quiet); code(err) != "noclone" {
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
