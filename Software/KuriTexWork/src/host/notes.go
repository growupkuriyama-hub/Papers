package main

// コメント。原稿とは別の非公開リポジトリ KuriTexWork-Comments と、data/notes だけを読み書きする。
//
//   - 1コメント＝1ファイル（comments/<作品の id>/<コメントの id>.json）
//   - 書いた版は消さずに足し、統合は「両方の版の和」を取るだけ。競合が起きず、文章も失われない
//   - 規則は src/common/notes-model.js と同じにすること
//   - 通信と送信は gitsync.go の部品を使う（force push はしない。comments/ 以外が変わるなら送らない）

import (
	"bytes"
	"cmp"
	"context"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"time"
)

const notesRepo, notesDir, maxNote = "growupkuriyama-hub/KuriTexWork-Comments", "comments", 1 << 20

var (
	reNote     = regexp.MustCompile(`^[a-z0-9][a-z0-9-]{7,39}$`)
	reNoteFile = regexp.MustCompile(`^([a-z0-9][a-z0-9_-]{0,63})/([a-z0-9][a-z0-9-]{7,39})\.json$`)
)

type noteFlag struct {
	V  bool   `json:"v"`
	At string `json:"at"`
}
type noteVersion struct {
	At   string `json:"at"`
	Text string `json:"text"`
}
type notePost struct {
	ID       string        `json:"id"`
	By       string        `json:"by"`
	At       string        `json:"at"`
	Deleted  noteFlag      `json:"deleted"`
	Versions []noteVersion `json:"versions"`
}
type noteAnchor struct {
	Kind  string  `json:"kind"`
	Page  int     `json:"page,omitempty"`
	X     float64 `json:"x,omitempty"`
	Y     float64 `json:"y,omitempty"`
	Quote string  `json:"quote,omitempty"`
	Pre   string  `json:"pre,omitempty"`
	Post  string  `json:"post,omitempty"`
}
type note struct {
	V        int        `json:"v"`
	ID       string     `json:"id"`
	Work     string     `json:"work"`
	Anchor   noteAnchor `json:"anchor"`
	Posts    []notePost `json:"posts"`
	Resolved noteFlag   `json:"resolved"`
	Deleted  noteFlag   `json:"deleted"`
}

func (n *note) sort() {
	for i := range n.Posts {
		slices.SortFunc(n.Posts[i].Versions, func(a, b noteVersion) int { return cmp.Or(cmp.Compare(a.At, b.At), cmp.Compare(a.Text, b.Text)) })
	}
	slices.SortFunc(n.Posts, func(a, b notePost) int { return cmp.Or(cmp.Compare(a.At, b.At), cmp.Compare(a.ID, b.ID)) })
}

func (n *note) bytes() []byte {
	var b bytes.Buffer
	e := json.NewEncoder(&b)
	e.SetEscapeHTML(false)
	e.SetIndent("", " ")
	e.Encode(n)
	return b.Bytes()
}

func parseNote(b []byte, work, id string) (*note, error) {
	var n note
	if err := json.Unmarshal(b, &n); err != nil {
		return nil, err
	}
	ok := len(b) <= maxNote && n.V == 1 && n.ID == id && n.Work == work && reID.MatchString(work) && reNote.MatchString(id) && len(n.Posts) > 0 && slices.Contains([]string{"text", "point", "page", "work"}, n.Anchor.Kind)
	for _, p := range n.Posts {
		ok = ok && p.ID != "" && len(p.Versions) > 0
	}
	if !ok {
		return nil, errors.New("コメントの形式が正しくありません")
	}
	n.sort()
	return &n, nil
}

func mergeFlag(a, b noteFlag) noteFlag {
	if a.At == b.At {
		return noteFlag{a.V || b.V, a.At}
	}
	if a.At > b.At {
		return a
	}
	return b
}

// mergeNote は b（GitHub 側・保存済みの側）に a を合わせる。
func mergeNote(a, b *note) *note {
	m := *b
	m.Resolved, m.Deleted = mergeFlag(a.Resolved, b.Resolved), mergeFlag(a.Deleted, b.Deleted)
	m.Posts = nil
	for _, q := range b.Posts {
		q.Versions = slices.Clone(q.Versions)
		m.Posts = append(m.Posts, q)
	}
	for _, p := range a.Posts {
		i := slices.IndexFunc(m.Posts, func(q notePost) bool { return q.ID == p.ID })
		if i < 0 {
			p.Versions = slices.Clone(p.Versions)
			m.Posts = append(m.Posts, p)
			continue
		}
		q := &m.Posts[i]
		q.Deleted = mergeFlag(p.Deleted, q.Deleted)
		for _, v := range p.Versions {
			if !slices.Contains(q.Versions, v) {
				q.Versions = append(q.Versions, v)
			}
		}
	}
	m.sort()
	return &m
}

func (h *Home) noteFile(rel string) string {
	return h.path("data", "notes", filepath.FromSlash(rel))
}

// notesWork は、gitsync.go の部品をコメント用リポジトリに向けて使うための仮の作品。id は「_」で始まるので、作品とは重ならない。
func (h *Home) notesWork(conf *Config) *Work {
	return &Work{Content: Content{ID: "_notes", Title: "コメント", Repository: notesRepo, Branch: "main", Directory: notesDir, Tex: "_.tex", Pdf: "_.pdf"}, home: h, conf: conf}
}

func (h *Home) notesList(work string) ([]json.RawMessage, error) {
	if !reID.MatchString(work) {
		return nil, fail("badargs", "作品の指定が正しくありません。")
	}
	out := []json.RawMessage{}
	list, err := os.ReadDir(h.noteFile(work))
	if err != nil && !errors.Is(err, os.ErrNotExist) {
		return nil, &AppError{Code: "io", Msg: "コメントを読み込めません。", Detail: err.Error()}
	}
	for _, e := range list {
		id, ok := strings.CutSuffix(e.Name(), ".json")
		if !ok || !reNote.MatchString(id) {
			continue
		}
		b, err := os.ReadFile(h.noteFile(work + "/" + e.Name()))
		if err != nil {
			return nil, &AppError{Code: "io", Msg: "コメントを読み込めません: " + e.Name(), Detail: err.Error()}
		}
		if n, err := parseNote(b, work, id); err == nil {
			out = append(out, n.bytes())
		}
	}
	return out, nil
}

// noteSave は、保存済みの内容に合わせてこの PC に書く。別のタブや同期が先に書いていても失わない。
func (h *Home) noteSave(raw json.RawMessage) (*note, error) {
	var k struct{ ID, Work string }
	json.Unmarshal(raw, &k)
	n, err := parseNote(raw, k.Work, k.ID)
	if err != nil {
		return nil, fail("badargs", "コメントの形式が正しくありません。")
	}
	unlock, err := h.notesWork(nil).lock("files", 30*time.Second)
	if err != nil {
		return nil, err
	}
	defer unlock()
	return h.putNote(n)
}

func (h *Home) putNote(n *note) (*note, error) { // files の鍵を持って呼ぶ
	rel := n.Work + "/" + n.ID + ".json"
	b, err := os.ReadFile(h.noteFile(rel))
	if err == nil {
		old, e := parseNote(b, n.Work, n.ID)
		if e != nil { // 壊れたファイルは上書きせず、脇に残す
			os.Rename(h.noteFile(rel), h.noteFile(rel)+"."+randHex()+".broken")
		} else {
			n = mergeNote(n, old)
		}
	} else if !errors.Is(err, os.ErrNotExist) {
		return nil, &AppError{Code: "io", Msg: "コメントを保存できませんでした。", Detail: err.Error()}
	}
	if err := writeFile(h.noteFile(rel), n.bytes()); err != nil {
		return nil, &AppError{Code: "io", Msg: "コメントを保存できませんでした。", Detail: err.Error()}
	}
	return n, nil
}

type notesResult struct {
	Pushed int `json:"pushed"`
	Pulled int `json:"pulled"`
}

// notesSync は全作品のコメントを同期する。quiet は、サインイン画面を出さない自動同期。
func (h *Home) notesSync(ctx context.Context, quiet bool) (*notesResult, error) {
	conf, err := h.loadConfig()
	if err != nil {
		return nil, err
	}
	w := h.notesWork(conf)
	unlock, err := w.lock("sync", 60*time.Second)
	if err != nil {
		return nil, err
	}
	defer unlock()
	if err := os.MkdirAll(w.repoDir(), 0o755); err != nil {
		return nil, err
	}
	g, err := w.git(w.repoDir())
	if err != nil {
		return nil, err
	}
	if quiet {
		g.extra = append(g.extra, "-c", "credential.interactive=false")
	}
	if u, _ := g.out(ctx, "config", "remote.origin.url"); u != w.remoteURL() {
		if err := w.initRepo(ctx, g); err != nil {
			return nil, err
		}
	}
	res := &notesResult{}
	for try := 1; ; try++ {
		if err := w.fetch(ctx, g); err != nil {
			return nil, err
		}
		remote, err := g.out(ctx, "rev-parse", w.remoteRef())
		if err != nil {
			return nil, explainGit(err, "最新状態の確認")
		}
		pl, err := h.notesPlan(ctx, w, g, remote, res)
		if err != nil || len(pl.push) == 0 {
			return res, err
		}
		tip, err := w.commit(ctx, g, remote, pl)
		if err != nil {
			return nil, err
		}
		if _, err = exec1(ctx, g, nil, nil, "push", "--quiet", "--no-verify", "--recurse-submodules=no", "origin", tip+":refs/heads/"+w.Branch); err == nil {
			res.Pushed = len(pl.push)
			return res, nil
		}
		var ge *gitError
		if !errors.As(err, &ge) || try >= 5 || !(strings.Contains(ge.stderr, "non-fast-forward") || strings.Contains(ge.stderr, "fetch first") || strings.Contains(ge.stderr, "cannot lock ref") || strings.Contains(ge.stderr, "stale info")) {
			return nil, explainGit(err, "コメントの送信")
		}
	}
}

// notesPlan は GitHub 側の新しい内容をこの PC へ取り込み、送るべきものを返す。
func (h *Home) notesPlan(ctx context.Context, w *Work, g *git, remote string, res *notesResult) (*plan, error) {
	t, err := w.tree(ctx, g, remote)
	if err != nil {
		return nil, err
	}
	need := map[string]entry{}
	for rel, e := range t {
		if !reNoteFile.MatchString(rel) {
			continue
		}
		if b, err := os.ReadFile(h.noteFile(rel)); err != nil || blobSHA(b) != e.sha {
			need[rel] = e
		}
	}
	shas := uniqueSHAs(need)
	if err := fetchBlobs(ctx, g, shas); err != nil {
		return nil, err
	}
	blobs, err := readBlobs(ctx, g, shas)
	if err != nil {
		return nil, err
	}
	unlock, err := w.lock("files", 30*time.Second)
	if err != nil {
		return nil, err
	}
	defer unlock()
	pl := &plan{push: map[string][]byte{}, mode: map[string]string{}}
	for rel, e := range need {
		m := reNoteFile.FindStringSubmatch(rel)
		theirs, err := parseNote(blobs[e.sha], m[1], m[2])
		if err != nil {
			delete(need, rel) // 読めないファイルには触れない
			continue
		}
		before, _ := os.ReadFile(h.noteFile(rel))
		mine, err := parseNote(before, m[1], m[2])
		now, err2 := h.putNote(theirs)
		if err2 != nil {
			return nil, err2
		}
		if err != nil || !bytes.Equal(mine.bytes(), now.bytes()) {
			res.Pulled++
		}
		if !bytes.Equal(now.bytes(), theirs.bytes()) {
			pl.push[rel], pl.mode[rel] = now.bytes(), "100644"
		}
	}
	works, _ := os.ReadDir(h.noteFile(""))
	for _, d := range works { // この PC にしか無いもの
		files, _ := os.ReadDir(h.noteFile(d.Name()))
		for _, f := range files {
			rel := d.Name() + "/" + f.Name()
			m := reNoteFile.FindStringSubmatch(rel)
			if _, there := t[rel]; there || m == nil {
				continue
			}
			b, err := os.ReadFile(h.noteFile(rel))
			if err != nil {
				return nil, &AppError{Code: "io", Msg: "コメントを読み込めません: " + rel, Detail: err.Error()}
			}
			if n, err := parseNote(b, m[1], m[2]); err == nil {
				pl.push[rel], pl.mode[rel] = n.bytes(), "100644"
			}
		}
	}
	return pl, nil
}
