package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestSplitSources(t *testing.T) {
	f := newFixture(t)
	must(t, f.w.fetchInitial(bg, quiet))
	put(t, filepath.Join(f.w.Dir(), "main.tex"), "\\input{b}\n% \\input{unused}\n100\\% \\input sec/a \n\\include{missing}\\input{../secret}\n")
	put(t, filepath.Join(f.w.Dir(), "b.tex"), "B\n\\input{sec/c.tex}\n")
	for _, n := range []string{"unused.tex", "sec/a.tex"} {
		put(t, filepath.Join(f.w.Dir(), n), "x\n")
	}
	put(t, filepath.Join(f.w.Dir(), "sec/c.tex"), "\\input{b}\n") // 循環しても止まる
	if got := strings.Join(f.w.sources(), " "); got != "main.tex b.tex sec/c.tex sec/a.tex" {
		t.Fatal(got)
	}
	for _, p := range []string{"../x.tex", "b.txt", "main.pdf", "_ktwbuild/main.tex", "none.tex", "/etc/passwd.tex"} {
		if _, err := f.w.withFile(p); err == nil {
			t.Error("通してはいけない: " + p)
		}
	}
	// 保存・下書き・控えは、主原稿と混ざらない
	w, err := f.w.withFile("sec/a.tex")
	must(t, err)
	_, h, err := w.readTex()
	must(t, err)
	must(t, w.writeDraft("下書き", h))
	if f.w.readDraft() != nil || w.readDraft() == nil {
		t.Fatal("下書きが混ざった")
	}
	_, err = w.saveTex("y\n", h, false)
	must(t, err)
	m, _ := filepath.Glob(filepath.Join(f.w.dataDir("backups"), "分割", "sec", "a", "*_a.tex"))
	if len(m) != 1 || slurp(t, m[0]) != "x\n" || slurp(t, f.w.Dir(), "sec", "a.tex") != "y\n" || w.readDraft() != nil {
		t.Fatal(m)
	}
	// PDF が今の原稿のものかどうかは、分割ファイルの変更も見る
	meta := &previewMeta{Hashes: f.w.inputHashes()}
	if !f.w.fresh(meta) {
		t.Fatal("変更前")
	}
	must(t, os.WriteFile(filepath.Join(f.w.Dir(), "b.tex"), []byte("B2"), 0o644))
	if f.w.fresh(meta) {
		t.Fatal("変更後")
	}
}
