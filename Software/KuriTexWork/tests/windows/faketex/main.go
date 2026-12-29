// 試験用の偽 pdflatex: 用意済みの組版結果を出力先へ複写するだけ（Windows 版 exe の起動・停止・検出の確認用）
package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"
)

func main() {
	if len(os.Args) > 1 && os.Args[1] == "--version" {
		fmt.Println("fake pdfTeX (test)")
		return
	}
	out, job := ".", "main"
	for _, a := range os.Args[1:] {
		if v, ok := strings.CutPrefix(a, "-output-directory="); ok {
			out = v
		}
		if v, ok := strings.CutPrefix(a, "-jobname="); ok {
			job = v
		}
	}
	src, _ := os.ReadFile(os.Args[len(os.Args)-1])
	if strings.Contains(string(src), "SLOW") {
		os.WriteFile("started.txt", nil, 0o644)
		time.Sleep(60 * time.Second)
	}
	exe, _ := os.Executable()
	for _, e := range []string{".pdf", ".synctex.gz", ".aux", ".log"} {
		if b, err := os.ReadFile(filepath.Join(filepath.Dir(exe), "result"+e)); err == nil {
			if err := os.WriteFile(filepath.Join(out, job+e), b, 0o644); err != nil {
				fmt.Println(err)
				os.Exit(2)
			}
		}
	}
}
