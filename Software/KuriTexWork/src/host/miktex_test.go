package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

// fakeMiKTeX は、本物の pdflatex を包み、受け取った引数を記録する MiKTeX の代役を作る。
func fakeMiKTeX(t *testing.T, script string) (dir, log string) {
	t.Helper()
	if runtime.GOOS == "windows" {
		t.Skip("代役はシェルスクリプト")
	}
	dir = t.TempDir()
	log = filepath.Join(dir, "args.txt")
	must(t, os.WriteFile(filepath.Join(dir, "pdflatex"), []byte("#!/bin/sh\nprintf '%s\\n' \"$*\" >> '"+log+"'\n"+script), 0o755))
	must(t, os.WriteFile(filepath.Join(dir, "initexmf"), []byte("#!/bin/sh\nexit 99\n"), 0o755))
	return
}

const enTeX = "\\documentclass{article}\\begin{document}Hello\\end{document}"

func TestMiKTeXInstaller(t *testing.T) {
	real, err := exec.LookPath("pdflatex")
	if err != nil {
		t.Skip("pdflatex がない")
	}
	// 代役は MiKTeX 専用の引数を受け取って捨て、本物で組版する
	dir, log := fakeMiKTeX(t, "[ \"$1\" = --enable-installer ] || exit 3\nshift\nexec '"+real+"' \"$@\"\n")
	w := compileWork(t, "pdflatex", enTeX)
	w.conf.Tools.TexBin = dir
	r, err := w.compile(bg, "pdflatex", quiet)
	must(t, err)
	b, _ := os.ReadFile(log)
	if !r.OK || !strings.HasPrefix(string(b), "--enable-installer ") || !strings.Contains(string(b), "-no-shell-escape") {
		t.Fatalf("%+v\n%s", r, b)
	}
	// TeX Live には付けない（付けると本物は起動に失敗する）
	if isMiKTeX(real) {
		t.Fatal("TeX Live を MiKTeX と誤認した")
	}
	w = compileWork(t, "pdflatex", enTeX)
	if r, err = w.compile(bg, "pdflatex", quiet); err != nil || !r.OK {
		t.Fatalf("%v %+v", err, r)
	}
}

func TestMiKTeXFatalReason(t *testing.T) {
	dir, _ := fakeMiKTeX(t, "echo 'Sorry, but pdflatex did not succeed.'\nexit 1\n")
	base := t.TempDir()
	t.Setenv("LOCALAPPDATA", base)
	put(t, filepath.Join(base, "MiKTeX", "miktex", "log", "pdflatex.log"),
		"2020-01-01 00:00:00,000+0900 FATAL pdflatex - old reason\n"+
			time.Now().Format("2006-01-02 15:04:05")+",000+0900 INFO pdflatex - starting\n"+
			time.Now().Format("2006-01-02 15:04:05")+",000+0900 FATAL pdflatex - new reason\n")
	w := compileWork(t, "pdflatex", enTeX)
	w.conf.Tools.TexBin = dir
	r, err := w.compile(bg, "pdflatex", quiet)
	must(t, err)
	if r.OK || len(r.Errors) != 1 || !strings.Contains(r.Errors[0].Msg, "new reason") || strings.Contains(r.Errors[0].Msg, "old reason") {
		t.Fatalf("%+v", r)
	}
}

// MiKTeX の upLaTeX は -synctex を知らず、付けると起動しない。dvipdfmx の自動導入の指定は名前が違う。
func TestMiKTeXUpLaTeX(t *testing.T) {
	up, err := exec.LookPath("uplatex")
	dp, err2 := exec.LookPath("dvipdfmx")
	if err != nil || err2 != nil {
		t.Skip("uplatex か dvipdfmx がない")
	}
	dir, _ := fakeMiKTeX(t, "exit 1\n")
	cfg := t.TempDir() // 日本語フォントの対応表（kanjix.map）を読まない設定。実機の MiKTeX と同じ状態
	must(t, os.WriteFile(filepath.Join(cfg, "dvipdfmx.cfg"), []byte("f pdftex.map\n"), 0o644))
	must(t, os.WriteFile(filepath.Join(dir, "uplatex"), []byte("#!/bin/sh\ncase \"$*\" in *-synctex*) echo 'unknown option'; exit 1;; esac\n[ \"$1\" = --enable-installer ] || exit 3\nshift\nexec '"+up+"' \"$@\"\n"), 0o755))
	must(t, os.WriteFile(filepath.Join(dir, "dvipdfmx"), []byte("#!/bin/sh\n[ \"$1\" = --miktex-enable-installer ] || exit 3\nshift\nexport DVIPDFMXINPUTS='"+cfg+"'\nexec '"+dp+"' \"$@\"\n"), 0o755))
	w := compileWork(t, "uplatex", "\\documentclass[uplatex,dvipdfmx]{jsarticle}\\begin{document}切断「実数」\\textbf{定理}\\end{document}")
	w.conf.Tools.TexBin = dir
	r, err := w.compile(bg, "uplatex", quiet)
	must(t, err)
	if !r.OK {
		t.Fatalf("%+v", r)
	}
}
