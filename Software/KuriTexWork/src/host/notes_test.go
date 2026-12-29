package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func notesFixture(t *testing.T) (h *Home, phone string) {
	base := filepath.Join(t.TempDir(), "栗山 貴之 のPC")
	gh := filepath.Join(base, "gh", "growupkuriyama-hub")
	h, phone = &Home{filepath.Join(base, "KuriTexWork")}, filepath.Join(base, "phone")
	must(t, os.MkdirAll(gh, 0o755))
	put(t, h.path("config", "contents.json"), `{"contents":[]}`)
	put(t, filepath.Join(base, "gitconfig"), "[user]\n name=T\n email=t@example.com\n[init]\n defaultBranch=main\n[url \"file://"+filepath.ToSlash(filepath.Join(base, "gh"))+"/\"]\n insteadOf=https://github.com/\n")
	t.Setenv("GIT_CONFIG_GLOBAL", filepath.Join(base, "gitconfig"))
	t.Setenv("GIT_CONFIG_NOSYSTEM", "1")
	repo := filepath.Join(gh, "KuriTexWork-Comments.git")
	sh(t, base, "git", "init", "-q", "--bare", repo)
	sh(t, repo, "git", "config", "uploadpack.allowFilter", "true")
	sh(t, repo, "git", "config", "uploadpack.allowAnySHA1InWant", "true")
	sh(t, base, "git", "clone", "-q", "https://github.com/"+notesRepo+".git", phone)
	otherCommit(t, phone, map[string]string{"README.md": "x\n"})
	return
}

func aNote(id, at, text string) *note {
	return &note{V: 1, ID: id, Work: "kanazawa", Anchor: noteAnchor{Kind: "point", Page: 3, X: .5, Y: .25, Quote: "弱生成力 <G>", Pre: "この", Post: "は"},
		Posts: []notePost{{ID: "p1", By: "スマホ", At: at, Versions: []noteVersion{{at, text}}}}}
}

func TestNotesSync(t *testing.T) {
	h, phone := notesFixture(t)
	const A, B = "aaaaaaaa-1", "bbbbbbbb-2"
	file := func(id string) string { return filepath.Join(phone, "comments", "kanazawa", id+".json") }
	sync := func(pushed, pulled int) {
		t.Helper()
		r, err := h.notesSync(bg, true)
		must(t, err)
		if r.Pushed != pushed || r.Pulled != pulled {
			t.Fatalf("%+v（期待 送信%d 受信%d）", r, pushed, pulled)
		}
	}
	list := func() (out []note) {
		l, err := h.notesList("kanazawa")
		must(t, err)
		for _, b := range l {
			var n note
			must(t, json.Unmarshal(b, &n))
			out = append(out, n)
		}
		return
	}
	sync(0, 0)
	// スマホ → PC
	otherCommit(t, phone, map[string]string{"comments/kanazawa/" + A + ".json": string(aNote(A, "2026-12-29T01:00:00.000Z", "スマホから").bytes())})
	sync(0, 1)
	sync(0, 0)
	if l := list(); len(l) != 1 || l[0].Posts[0].Versions[0].Text != "スマホから" {
		t.Fatalf("%+v", l)
	}
	// PC → スマホ
	raw, _ := json.Marshal(aNote(B, "2026-12-29T02:00:00.000Z", "PC から"))
	_, err := h.noteSave(raw)
	must(t, err)
	sync(1, 0)
	sync(0, 0)
	sh(t, phone, "git", "pull", "-q", "origin", "main")
	if s := slurp(t, file(B)); !strings.Contains(s, "PC から") || !strings.Contains(s, "<G>") || slurp(t, phone, "README.md") != "x\n" {
		t.Fatal(s)
	}
	// 同じコメントを両方で編集・返信しても、どちらの文章も残り、新しい方が表示される
	mine, theirs := aNote(A, "2026-12-29T01:00:00.000Z", "スマホから"), aNote(A, "2026-12-29T01:00:00.000Z", "スマホから")
	mine.Posts[0].Versions = append(mine.Posts[0].Versions, noteVersion{"2026-12-29T03:00:00.000Z", "PC で直した"})
	mine.Posts = append(mine.Posts, notePost{ID: "r1", By: "PC", At: "2026-12-29T03:01:00.000Z", Versions: []noteVersion{{"2026-12-29T03:01:00.000Z", "PC の返信"}}})
	theirs.Posts[0].Versions = append(theirs.Posts[0].Versions, noteVersion{"2026-12-29T04:00:00.000Z", "スマホで直した"})
	theirs.Posts = append(theirs.Posts, notePost{ID: "r2", By: "スマホ", At: "2026-12-29T02:59:00.000Z", Versions: []noteVersion{{"2026-12-29T02:59:00.000Z", "スマホの返信"}}})
	theirs.Resolved = noteFlag{true, "2026-12-29T04:01:00.000Z"}
	raw, _ = json.Marshal(mine)
	_, err = h.noteSave(raw)
	must(t, err)
	otherCommit(t, phone, map[string]string{"comments/kanazawa/" + A + ".json": string(theirs.bytes()), "comments/kanazawa/broken-note.json": "{", "comments/memo.txt": "無関係"})
	sync(1, 1)
	sync(0, 0)
	n := list()[0]
	if len(n.Posts) != 3 || n.Posts[1].ID != "r2" || len(n.Posts[0].Versions) != 3 || n.Posts[0].Versions[2].Text != "スマホで直した" || !n.Resolved.V {
		t.Fatalf("%+v", n)
	}
	sh(t, phone, "git", "pull", "-q", "origin", "main")
	if slurp(t, phone, "comments", "kanazawa", "broken-note.json") != "{" || slurp(t, phone, "comments", "memo.txt") != "無関係" {
		t.Fatal("無関係なファイルを変えた")
	}
	// スマホ版（JavaScript）の統合と同じ結果になる
	if _, err := exec.LookPath("node"); err == nil {
		put(t, filepath.Join(phone, "a.json"), string(mine.bytes()))
		put(t, filepath.Join(phone, "b.json"), string(theirs.bytes()))
		put(t, filepath.Join(phone, "go.json"), string(n.bytes()))
		wd, _ := os.Getwd()
		put(t, filepath.Join(phone, "m.mjs"), `import{merge,same}from"file://`+filepath.ToSlash(wd)+`/../common/notes-model.js";import{readFileSync as r}from"fs";const j=f=>JSON.parse(r(f));
const g=j("go.json");console.log(same(merge(j("a.json"),j("b.json")),g),same(merge(j("b.json"),j("a.json")),g),same(merge(g,j("a.json")),g))`)
		if out := strings.TrimSpace(sh(t, phone, "node", "--no-warnings", "m.mjs")); out != "true true true" {
			t.Fatal(out)
		}
	}
	// 通信できなくても保存でき、つながったら送る
	c := aNote("cccccccc-3", "2026-12-29T05:00:00.000Z", "圏外")
	raw, _ = json.Marshal(c)
	_, err = h.noteSave(raw)
	must(t, err)
	gh := filepath.Join(filepath.Dir(phone), "gh")
	must(t, os.Rename(gh, gh+"x"))
	if _, err := h.notesSync(bg, true); err == nil {
		t.Fatal("失敗するはず")
	}
	must(t, os.Rename(gh+"x", gh))
	sync(1, 0)
}

func TestNoteRefusals(t *testing.T) {
	h, _ := notesFixture(t)
	for _, f := range []func(*note){func(n *note) { n.ID = "../../x" }, func(n *note) { n.Work = "../a" }, func(n *note) { n.Posts = nil }, func(n *note) { n.V = 2 }, func(n *note) { n.Work = "a/b" }} {
		n := aNote("aaaaaaaa-1", "2026-12-29T01:00:00.000Z", "x")
		f(n)
		raw, _ := json.Marshal(n)
		if _, err := h.noteSave(raw); code(err) != "badargs" {
			t.Fatalf("%v: %s", err, raw)
		}
	}
	if _, err := h.notesList("../.."); code(err) != "badargs" {
		t.Fatal(err)
	}
}
