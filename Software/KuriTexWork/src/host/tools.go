package main

import (
	"context"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"time"
)

func isExec(p string) bool {
	fi, err := os.Stat(p)
	return err == nil && !fi.IsDir()
}

func findGit(c *Config) string {
	if c != nil && c.Tools.Git != "" && isExec(c.Tools.Git) {
		return c.Tools.Git
	}
	if p, err := exec.LookPath("git"); err == nil {
		return p
	}
	for _, p := range gitCandidates() {
		if isExec(p) {
			return p
		}
	}
	return ""
}

type texTools struct{ dirs []string }

// findTeX は TeX の場所を、設定 → PATH → 標準的な導入先 の順に探す。
func findTeX(c *Config) *texTools {
	t := &texTools{}
	add := func(d string) {
		if d == "" {
			return
		}
		for _, x := range t.dirs {
			if strings.EqualFold(x, d) {
				return
			}
		}
		if isExec(filepath.Join(d, "pdflatex"+exeExt)) || isExec(filepath.Join(d, "lualatex"+exeExt)) {
			t.dirs = append(t.dirs, d)
		}
	}
	if c != nil {
		add(c.Tools.TexBin)
	}
	for _, d := range filepath.SplitList(os.Getenv("PATH")) {
		add(d)
	}
	for _, d := range texCandidates() {
		add(d)
	}
	return t
}

func (t *texTools) find(name string) string {
	for _, d := range t.dirs {
		if p := filepath.Join(d, name+exeExt); isExec(p) {
			return p
		}
	}
	return ""
}

// isMiKTeX は、エンジンと同じ場所に MiKTeX だけが持つ initexmf があるかで判定する（起動はしない）。
func isMiKTeX(bin string) bool {
	return isExec(filepath.Join(filepath.Dir(bin), "initexmf"+exeExt))
}

// miktexFatal は、MiKTeX 自身の記録から、since 以後の異常終了の理由を取り出す。
func miktexFatal(cmd string, since time.Time) string {
	base := os.Getenv("LOCALAPPDATA")
	if base == "" {
		return ""
	}
	p := filepath.Join(base, "MiKTeX", "miktex", "log", cmd+".log")
	fi, err := os.Stat(p)
	if err != nil || fi.ModTime().Before(since.Add(-2*time.Second)) {
		return ""
	}
	f, err := os.Open(p)
	if err != nil {
		return ""
	}
	defer f.Close()
	const size = 64 << 10
	if fi.Size() > size {
		f.Seek(-size, io.SeekEnd)
	}
	b, _ := io.ReadAll(io.LimitReader(f, size))
	from := since.Add(-2 * time.Second).Format("2006-01-02 15:04:05")
	var out []string
	for _, l := range strings.Split(strings.ToValidUTF8(string(b), "?"), "\n") {
		if l = strings.TrimSpace(l); strings.Contains(l, " FATAL ") && l >= from {
			out = append(out, l)
		}
	}
	return strings.Join(out[max(len(out)-8, 0):], "\n")
}

// newestFirst は texlive\2024, texlive\2025 … を新しい順に並べる。
func newestFirst(pattern string) []string {
	m, _ := filepath.Glob(pattern)
	sort.Sort(sort.Reverse(sort.StringSlice(m)))
	return m
}

func capture(bin string, args ...string) string {
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, bin, args...)
	hideWindow(cmd)
	b, _ := cmd.CombinedOutput()
	return strings.TrimSpace(strings.ToValidUTF8(string(b), "?"))
}

func firstLine(s string) string { l, _, _ := strings.Cut(s, "\n"); return strings.TrimSpace(l) }

func environmentReport(h *Home) string {
	var b strings.Builder
	c, err := h.loadConfig()
	p := func(f string, a ...any) { fmt.Fprintf(&b, f+"\n", a...) }
	p("KuriTexWork %s", version)
	p("データの場所: %s", h.Dir)
	if err != nil {
		p("× 設定ファイル: %s", err)
	} else {
		p("○ 設定ファイル: 登録作品 %d件", len(c.Contents))
		for _, x := range c.Problems {
			p("× 設定ファイルの誤り: %s", x)
		}
	}
	if g := findGit(c); g != "" {
		p("○ Git: %s（%s）", firstLine(capture(g, "--version")), g)
		if gcm := capture(g, "credential-manager", "--version"); strings.Contains(gcm, "not a git command") || gcm == "" {
			p("× Git Credential Manager がありません。最新の Git for Windows を入れ直してください: https://gitforwindows.org/")
		} else {
			p("○ Git Credential Manager: %s", firstLine(gcm))
		}
	} else {
		p("× Git が見つかりません。導入方法: https://gitforwindows.org/ からインストール（または winget install --id Git.Git -e）")
	}
	t := findTeX(c)
	if len(t.dirs) == 0 {
		p("× TeX が見つかりません。導入方法: https://www.tug.org/texlive/ から TeX Live をインストール")
		p("   導入済みの場合は config\\contents.json の tools.texBin に、pdflatex.exe のあるフォルダーを指定してください。")
		return b.String()
	}
	p("○ TeX: %s", t.dirs[0])
	if isMiKTeX(filepath.Join(t.dirs[0], "pdflatex"+exeExt)) {
		p("○ MiKTeX: 組版で足りないパッケージだけを自動導入します（MiKTeX の設定は変えません）")
	}
	for _, id := range []string{"pdflatex", "lualatex", "xelatex", "uplatex"} {
		if bin := t.find(engines[id].cmd); bin != "" {
			p("○ %s: %s", engines[id].name, firstLine(capture(bin, "--version")))
		} else {
			p("－ %s: ありません（使わない場合は問題ありません）", engines[id].name)
		}
	}
	if k := t.find("kpsewhich"); k != "" {
		for _, f := range [][2]string{{"CJKutf8.sty", "日本語 pdfLaTeX（CJKutf8）"}, {"c70ipxm.fd", "IPAex明朝 Type1（ipxm）"}} {
			if capture(k, f[0]) != "" {
				p("○ %s", f[1])
			} else {
				p("× %s がありません。TeX Live: tlmgr install cjk ipaex-type1 ／ MiKTeX: 初回組版時に自動導入されます", f[1])
			}
		}
	}
	return b.String()
}
