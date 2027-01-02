package main

// \input などで分割された原稿。主原稿（Tex）と同じように開き、保存・下書き・控えの対象にする。

import (
	"maps"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"strings"
)

// src は、いま読み書きの対象にしている原稿ファイル。指定がなければ主原稿。
func (w *Work) src() string {
	if w.file != "" {
		return w.file
	}
	return w.Tex
}

// withFile は、作品内の .tex ファイルを読み書きの対象にする。
func (w *Work) withFile(rel string) (*Work, error) {
	if rel == "" || rel == w.Tex {
		return w, nil
	}
	if !safeRel(rel) || !strings.HasSuffix(rel, ".tex") || strings.HasPrefix(rel, buildDir+"/") {
		return nil, fail("badargs", "この作品の .tex ファイルではありません: %s", rel)
	}
	if fi, err := os.Lstat(filepath.Join(w.Dir(), filepath.FromSlash(rel))); err != nil || !fi.Mode().IsRegular() {
		return nil, fail("nofile", "ファイルが見つかりません: %s", rel)
	}
	x := *w
	x.file = rel
	return &x, nil
}

func (a workArg) open(h *Home) (*Work, error) {
	w, err := h.work(a.Work)
	if err != nil {
		return nil, err
	}
	return w.withFile(a.File)
}

var (
	reInput     = regexp.MustCompile(`\\(?:input|include|subfile)\s*\{\s*([^{}]+?)\s*\}|\\input\s+([^\s{}%\\]+)`)
	reTeXRemark = regexp.MustCompile(`(?m)(^|[^\\])%.*$`)
)

// sources は、主原稿と、そこから読み込まれる作品内の .tex ファイルを、読み込む順に返す。
func (w *Work) sources() []string {
	have := map[string]bool{}
	for _, f := range w.projectFiles() {
		have[f] = strings.HasSuffix(f, ".tex")
	}
	out, seen := []string{}, map[string]bool{}
	var visit func(rel string)
	visit = func(rel string) {
		seen[rel] = true
		out = append(out, rel)
		b, err := os.ReadFile(filepath.Join(w.Dir(), filepath.FromSlash(rel)))
		if err != nil {
			return
		}
		for _, m := range reInput.FindAllStringSubmatch(reTeXRemark.ReplaceAllString(string(b), "$1"), -1) {
			n := strings.Trim(m[1]+m[2], `"`)
			if path.Ext(n) != ".tex" {
				n += ".tex"
			}
			for _, p := range []string{path.Clean(n), path.Join(path.Dir(rel), n)} {
				if have[p] {
					if !seen[p] {
						visit(p)
					}
					break
				}
			}
		}
	}
	visit(w.Tex)
	return out
}

// inputHashes は、PDF がどの原稿から作られたかを記録するための、作品内の原稿の照合値。
func (w *Work) inputHashes() map[string]string {
	m := map[string]string{}
	for _, f := range w.projectFiles() {
		switch path.Ext(f) {
		case ".tex", ".bib", ".sty", ".cls":
			if b, err := os.ReadFile(filepath.Join(w.Dir(), filepath.FromSlash(f))); err == nil {
				m[f] = hashOf(b)
			}
		}
	}
	return m
}

// fresh は、PDF が今の原稿から作られたものかどうか。
func (w *Work) fresh(m *previewMeta) bool {
	if m.Hashes != nil {
		return maps.Equal(m.Hashes, w.inputHashes())
	}
	_, h, err := w.readTex() // 1.9.1 以前に作った PDF は、主原稿の照合値だけを持つ
	return err == nil && h == m.TexHash && len(w.sources()) == 1
}
