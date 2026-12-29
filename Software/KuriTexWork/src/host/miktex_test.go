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
