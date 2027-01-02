package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"
)

// 全刷新の手間が、作品の数に比例して増えないこと。git の起動回数で数える（Windows では git の起動そのものが遅い）。
// KTW_GIT_DELAY=0.08 のようにすると、起動のたびに待たせて所要時間の目安も測れる。
func TestFullRefreshSpeed(t *testing.T) {
	real, err := exec.LookPath("git")
	must(t, err)
	h, _, other := cloneFixture(t)
	const n = 50
	repo := func(i int) string { return cloneNames[i%2] }
	files := [2]map[string]string{{}, {}}
	var conf []string
	for i := range n {
		d := fmt.Sprintf("作品 %02d", i)
		files[i%2][d+"/main.tex"], files[i%2][d+"/図/a.txt"] = "v1 "+d+"\n", "fig\n"
		conf = append(conf, fmt.Sprintf(`{"id":"w%02d","title":"%s","repository":"growupkuriyama-hub/%s","directory":"%s"}`, i, d, repo(i), d))
	}
	for i, r := range cloneNames {
		otherCommit(t, filepath.Join(other, r), files[i])
	}
	log, wrap := filepath.Join(t.TempDir(), "log"), filepath.Join(t.TempDir(), "git")
	delay := os.Getenv("KTW_GIT_DELAY")
	if delay == "" {
		delay = "0"
	}
	must(t, os.WriteFile(wrap, []byte("#!/bin/sh\necho \"$*\" >> '"+log+"'\nsleep "+delay+"\nexec '"+real+"' \"$@\"\n"), 0o755))
	setup := func(git string) {
		put(t, h.path("config", "contents.json"), `{"contents":[`+strings.Join(conf, ",")+`],"tools":{"git":`+strconv.Quote(git)+`}}`)
	}
	setup(real)
	for i := range n {
		w, err := h.work(fmt.Sprintf("w%02d", i))
		must(t, err)
		must(t, w.fetchInitial(bg, quiet))
	}
	setup(wrap)
	run := func(label string, changed, limit int) {
		t.Helper()
		os.Remove(log)
		t0 := time.Now()
		r, err := h.fullRefresh(bg, quiet)
		must(t, err)
		b, _ := os.ReadFile(log)
		calls := strings.Count(string(b), "\n")
		t.Logf("%s: git %d回、%.1f秒", label, calls, time.Since(t0).Seconds())
		if len(r.Works) != changed {
			t.Fatalf("%s: %+v", label, r.Works)
		}
		for _, w := range r.Works {
			if w.Error != "" {
				t.Fatalf("%s: %+v", label, w)
			}
		}
		if calls > limit {
			t.Errorf("%s: git を%d回起動した（上限 %d）", label, calls, limit)
		}
		// 取得済みの clone にある内容を、GitHub から取り直さない
		for _, l := range strings.Split(string(b), "\n") {
			if strings.Contains(l, " fetch ") && !strings.Contains(l, "-C ") && !strings.Contains(l, ".insteadOf=") {
				t.Errorf("%s: 余分な通信: %s", label, l)
			}
		}
	}
	run("初回", 0, 25)
	run("変更なし", 0, 25)
	otherCommit(t, filepath.Join(other, "Papers"), map[string]string{"作品 00/main.tex": "v2\n", "作品 00/図/b.txt": "new\n", "作品 02/main.tex": "v2\n"})
	run("2作品が変更", 2, 60)
	if slurp(t, h.path("works", "w00", "main.tex")) != "v2\n" || slurp(t, h.path("works", "w00", "図", "b.txt")) != "new\n" || slurp(t, h.path("works", "w02", "main.tex")) != "v2\n" {
		t.Fatal("最新版になっていない")
	}
	run("変更後の2回目", 0, 25)
	// clone がなくなっても、作品はそれだけで使える（次の「Up決定🔥」が GitHub と直接同期できる）
	must(t, os.RemoveAll(filepath.Join(filepath.Dir(other), "Documents")))
	w, err := h.work("w00")
	must(t, err)
	put(t, h.path("works", "w00", "main.tex"), "mine\n")
	u, err := w.update(bg, quiet)
	must(t, err)
	if u.Status != "pushed" {
		t.Fatalf("%+v", u)
	}
	sh(t, w.repoDir(), "git", "fsck", "--connectivity-only")
}
