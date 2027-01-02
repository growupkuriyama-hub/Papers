package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"strings"
)

// Home は KuriTexWork のデータ一式を置くフォルダー（既定: %USERPROFILE%\KuriTexWork）。
type Home struct{ Dir string }

func (h *Home) path(p ...string) string { return filepath.Join(append([]string{h.Dir}, p...)...) }

type Content struct {
	ID         string `json:"id"`
	Title      string `json:"title"`
	Repository string `json:"repository"`
	Branch     string `json:"branch"`
	Directory  string `json:"directory"`
	Tex        string `json:"tex"`
	Pdf        string `json:"pdf"`
	Engine     string `json:"engine"`
	Tag        string `json:"tag,omitempty"`
}

type Config struct {
	Contents []Content  `json:"contents"`
	Groups   [][]string `json:"groups,omitempty"`
	Tools    struct {
		TexBin string `json:"texBin"`
		Git    string `json:"git"`
	} `json:"tools"`
	Problems []string `json:"-"`
}

var (
	reGroup  = regexp.MustCompile(`^[a-z][a-z0-9_-]*package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"strings"
)

// Home は KuriTexWork のデータ一式を置くフォルダー（既定: %USERPROFILE%\KuriTexWork）。
type Home struct{ Dir string }

func (h *Home) path(p ...string) string { return filepath.Join(append([]string{h.Dir}, p...)...) }

type Content struct {
	ID         string `json:"id"`
	Title      string `json:"title"`
	Repository string `json:"repository"`
	Branch     string `json:"branch"`
	Directory  string `json:"directory"`
	Tex        string `json:"tex"`
	Pdf        string `json:"pdf"`
	Engine     string `json:"engine"`
	Tag        string `json:"tag,omitempty"`
}

type Config struct {
	Contents []Content  `json:"contents"`
	Groups   [][]string `json:"groups,omitempty"`
	Tools    struct {
		TexBin string `json:"texBin"`
		Git    string `json:"git"`
	} `json:"tools"`
	Problems []string `json:"-"`
}

var (
	)
	reID     = regexp.MustCompile(`^[a-z0-9][a-z0-9_-]{0,63}$`)
	reRepo   = regexp.MustCompile(`^[A-Za-z0-9][A-Za-z0-9-]*/[A-Za-z0-9._-]+$`)
	reBranch = regexp.MustCompile(`^[A-Za-z0-9][A-Za-z0-9._/-]*$`)
	reDevice = regexp.MustCompile(`(?i)^(con|prn|aux|nul|com[0-9]|lpt[0-9])(\..*)?$`)
)

// safeRel は「作業フォルダー内を指す、Windows でも有効な相対パス」だけを通す。
func safeRel(p string) bool {
	if p == "" || strings.ContainsAny(p, "\\:*?\"<>|") || path.Clean(p) != p || path.IsAbs(p) {
		return false
	}
	for _, c := range strings.Split(p, "/") {
		if c == "" || strings.HasPrefix(c, ".") || strings.HasSuffix(c, ".") || strings.HasSuffix(c, " ") || reDevice.MatchString(c) {
			return false
		}
		for _, r := range c {
			if r < 0x20 {
				return false
			}
		}
	}
	return true
}

func (c *Content) check() string {
	c.Directory = strings.Trim(c.Directory, "/")
	if c.Branch == "" {
		c.Branch = "main"
	}
	if c.Tex == "" {
		c.Tex = "main.tex"
	}
	if c.Pdf == "" {
		c.Pdf = strings.TrimSuffix(c.Tex, path.Ext(c.Tex)) + ".pdf"
	}
	if c.Engine == "" {
		c.Engine = "pdflatex"
	}
	switch {
	case !reID.MatchString(c.ID) || reDevice.MatchString(c.ID):
		return "id は半角の英小文字・数字・ハイフン・下線で指定してください"
	case strings.TrimSpace(c.Title) == "":
		return "title がありません"
	case !reRepo.MatchString(c.Repository) || strings.Contains(c.Repository, ".."):
		return "repository は「所有者/リポジトリ名」の形で指定してください"
	case !reBranch.MatchString(c.Branch) || strings.Contains(c.Branch, ".."):
		return "branch が正しくありません"
	case !safeRel(c.Directory):
		return "directory はリポジトリ内のフォルダーを / 区切りで指定してください"
	case !safeRel(c.Tex) || !strings.HasSuffix(c.Tex, ".tex"):
		return "tex は directory 内の .tex ファイルを指定してください"
	case !safeRel(c.Pdf):
		return "pdf が正しくありません"
	case engines[c.Engine] == nil:
		return "engine は pdflatex / lualatex / xelatex / uplatex のいずれかです"
	}
	return ""
}

// readConfig は設定ファイル1つを読む。誤りのある項目だけを除き、理由を Problems に残す。
func readConfig(file string) (*Config, error) {
	b, err := os.ReadFile(file)
	if err != nil {
		return nil, &AppError{Code: "config", Msg: "コンテンツ設定ファイルを読めません: " + file, Detail: err.Error()}
	}
	return parseConfig(b, file)
}

func parseConfig(b []byte, file string) (*Config, error) {
	b = bytes.TrimPrefix(b, []byte("\xef\xbb\xbf"))
	var c Config
	if err := json.Unmarshal(b, &c); err != nil {
		line := 0
		var se *json.SyntaxError
		var te *json.UnmarshalTypeError
		if errors.As(err, &se) {
			line = bytes.Count(b[:min(int(se.Offset), len(b))], []byte("\n")) + 1
		} else if errors.As(err, &te) {
			line = bytes.Count(b[:min(int(te.Offset), len(b))], []byte("\n")) + 1
		}
		return nil, &AppError{Code: "config", Msg: fmt.Sprintf("コンテンツ設定ファイルの書式が正しくありません（%d行目付近）。", line), Detail: file + "\n" + err.Error()}
	}
	if c.Groups != nil {
		ids := map[string]bool{}
		for _, g := range c.Groups {
			if len(g) != 2 || !regexp.MustCompile(`^[a-z][a-z0-9_-]*package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"strings"
)

// Home は KuriTexWork のデータ一式を置くフォルダー（既定: %USERPROFILE%\KuriTexWork）。
type Home struct{ Dir string }

func (h *Home) path(p ...string) string { return filepath.Join(append([]string{h.Dir}, p...)...) }

type Content struct {
	ID         string `json:"id"`
	Title      string `json:"title"`
	Repository string `json:"repository"`
	Branch     string `json:"branch"`
	Directory  string `json:"directory"`
	Tex        string `json:"tex"`
	Pdf        string `json:"pdf"`
	Engine     string `json:"engine"`
	Tag        string `json:"tag,omitempty"`
}

type Config struct {
	Contents []Content `json:"contents"`
	Groups [][]string `json:"groups,omitempty"`
	Tools    struct {
		TexBin string `json:"texBin"`
		Git    string `json:"git"`
	} `json:"tools"`
	Problems []string `json:"-"`
}

var (
	reID     = regexp.MustCompile(`^[a-z0-9][a-z0-9_-]{0,63}$`)
	reRepo   = regexp.MustCompile(`^[A-Za-z0-9][A-Za-z0-9-]*/[A-Za-z0-9._-]+$`)
	reBranch = regexp.MustCompile(`^[A-Za-z0-9][A-Za-z0-9._/-]*$`)
	reDevice = regexp.MustCompile(`(?i)^(con|prn|aux|nul|com[0-9]|lpt[0-9])(\..*)?$`)
)

// safeRel は「作業フォルダー内を指す、Windows でも有効な相対パス」だけを通す。
func safeRel(p string) bool {
	if p == "" || strings.ContainsAny(p, "\\:*?\"<>|") || path.Clean(p) != p || path.IsAbs(p) {
		return false
	}
	for _, c := range strings.Split(p, "/") {
		if c == "" || strings.HasPrefix(c, ".") || strings.HasSuffix(c, ".") || strings.HasSuffix(c, " ") || reDevice.MatchString(c) {
			return false
		}
		for _, r := range c {
			if r < 0x20 {
				return false
			}
		}
	}
	return true
}

func (c *Content) check() string {
	c.Directory = strings.Trim(c.Directory, "/")
	if c.Branch == "" {
		c.Branch = "main"
	}
	if c.Tex == "" {
		c.Tex = "main.tex"
	}
	if c.Pdf == "" {
		c.Pdf = strings.TrimSuffix(c.Tex, path.Ext(c.Tex)) + ".pdf"
	}
	if c.Engine == "" {
		c.Engine = "pdflatex"
	}
	switch {
	case !reID.MatchString(c.ID) || reDevice.MatchString(c.ID):
		return "id は半角の英小文字・数字・ハイフン・下線で指定してください"
	case strings.TrimSpace(c.Title) == "":
		return "title がありません"
	case !reRepo.MatchString(c.Repository) || strings.Contains(c.Repository, ".."):
		return "repository は「所有者/リポジトリ名」の形で指定してください"
	case !reBranch.MatchString(c.Branch) || strings.Contains(c.Branch, ".."):
		return "branch が正しくありません"
	case !safeRel(c.Directory):
		return "directory はリポジトリ内のフォルダーを / 区切りで指定してください"
	case !safeRel(c.Tex) || !strings.HasSuffix(c.Tex, ".tex"):
		return "tex は directory 内の .tex ファイルを指定してください"
	case !safeRel(c.Pdf):
		return "pdf が正しくありません"
	case engines[c.Engine] == nil:
		return "engine は pdflatex / lualatex / xelatex / uplatex のいずれかです"
	}
	return ""
}

// readConfig は設定ファイル1つを読む。誤りのある項目だけを除き、理由を Problems に残す。
func readConfig(file string) (*Config, error) {
	b, err := os.ReadFile(file)
	if err != nil {
		return nil, &AppError{Code: "config", Msg: "コンテンツ設定ファイルを読めません: " + file, Detail: err.Error()}
	}
	return parseConfig(b, file)
}

func parseConfig(b []byte, file string) (*Config, error) {
	b = bytes.TrimPrefix(b, []byte("\xef\xbb\xbf"))
	var c Config
	if err := json.Unmarshal(b, &c); err != nil {
		line := 0
		var se *json.SyntaxError
		var te *json.UnmarshalTypeError
		if errors.As(err, &se) {
			line = bytes.Count(b[:min(int(se.Offset), len(b))], []byte("\n")) + 1
		} else if errors.As(err, &te) {
			line = bytes.Count(b[:min(int(te.Offset), len(b))], []byte("\n")) + 1
		}
		return nil, &AppError{Code: "config", Msg: fmt.Sprintf("コンテンツ設定ファイルの書式が正しくありません（%d行目付近）。", line), Detail: file + "\n" + err.Error()}
	}
	).MatchString(g[0]) || ids[g[0]] || strings.TrimSpace(g[1]) == "" {
				c.Problems = append(c.Problems, "作品分類の設定が正しくありません")
				break
			}
			ids[g[0]] = true
		}
		if !ids["content"] {
			c.Problems = append(c.Problems, "作品分類に content がありません")
		}
	}
	seen := map[string]bool{}
	good := []Content{}
	for i, x := range c.Contents {
		p := x.check()
		if p == "" && seen[x.ID] {
			p = "id が重複しています"
		}
		if p != "" {
			c.Problems = append(c.Problems, fmt.Sprintf("%d件目（%s%s）: %s", i+1, x.ID, x.Title, p))
			continue
		}
		seen[x.ID] = true
		good = append(good, x)
	}
	c.Contents = good
	return &c, nil
}

// loadConfig は作品一覧を作る。
//   - extension/contents.json … GitHub で管理する公式の一覧。「バージョン更新」で届く
//   - config/contents.json    … このPCだけの追加分と tools。更新では決して書き換えない
//
// 同じ id は公式の内容を使い、このPCだけの作品は後ろに並べる。
func (h *Home) loadConfig() (*Config, error) {
	official, oerr := readConfig(h.path("extension", "contents.json"))
	local, lerr := readConfig(h.path("config", "contents.json"))
	if oerr != nil {
		if _, err := os.Stat(h.path("extension", "contents.json")); err == nil && local != nil {
			local.Problems = append(local.Problems, oerr.Error())
		}
		return local, lerr
	}
	if lerr != nil {
		if _, err := os.Stat(h.path("config", "contents.json")); err == nil {
			official.Problems = append(official.Problems, "このPCの設定ファイル: "+lerr.Error())
		}
		return official, nil
	}
	have := map[string]bool{}
	for _, x := range official.Contents {
		have[x.ID] = true
	}
	for _, x := range local.Contents {
		if !have[x.ID] {
			official.Contents = append(official.Contents, x)
		}
	}
	official.Tools = local.Tools
	official.Problems = append(official.Problems, local.Problems...)
	return official, nil
}

// Work は登録済みの1作品。
type Work struct {
	Content
	home *Home
	conf *Config
	file string // 主原稿以外を読み書きするときの相対パス（withFile）
}

func (h *Home) work(id string) (*Work, error) {
	c, err := h.loadConfig()
	if err != nil {
		return nil, err
	}
	for _, x := range c.Contents {
		if x.ID == id {
			return &Work{Content: x, home: h, conf: c}, nil
		}
	}
	for _, p := range c.Problems {
		if strings.Contains(p, id) {
			return nil, fail("unknown", "作品「%s」の設定に誤りがあります。%s", id, p)
		}
	}
	return nil, fail("unknown", "作品「%s」は登録されていません。", id)
}
