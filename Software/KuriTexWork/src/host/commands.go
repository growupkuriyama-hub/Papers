package main

import (
	"context"
	"encoding/json"
	"errors"
	"os"
	"time"
)

// 拡張機能から呼べるのは、ここに列挙した命令だけ。任意コマンドの実行手段は無い。
var commands map[string]handler

// 受信順に処理する命令
var inline = map[string]bool{"save": true, "draft": true, "dropDraft": true, "read": true, "state": true}

func on[T any](f func(s *server, id int64, a T) (any, []byte, error)) handler {
	return func(s *server, id int64, raw json.RawMessage) (any, []byte, error) {
		var a T
		if len(raw) > 0 {
			if err := json.Unmarshal(raw, &a); err != nil {
				return nil, nil, fail("badargs", "命令の引数が正しくありません。")
			}
		}
		return f(s, id, a)
	}
}

type none struct{}
type workArg struct {
	Work string `json:"work"`
	File string `json:"file"` // 分割ファイル。空なら主原稿
}

func init() {
	commands = map[string]handler{
		"hello": on(func(s *server, _ int64, _ none) (any, []byte, error) {
			return map[string]string{"version": version}, nil, nil
		}),
		"contents": on(func(s *server, _ int64, _ none) (any, []byte, error) {
			c, err := s.home.loadConfig()
			if err != nil {
				return nil, nil, err
			}
			type item struct {
				ID    string `json:"id"`
				Title string `json:"title"`
			}
			items := []item{}
			for _, x := range c.Contents {
				items = append(items, item{x.ID, x.Title})
			}
			return map[string]any{"contents": items, "problems": c.Problems, "last": s.home.readState("_last")}, nil, nil
		}),
		"open": on(func(s *server, _ int64, a workArg) (any, []byte, error) {
			w, err := s.home.work(a.Work)
			if err != nil {
				return nil, nil, err
			}
			return map[string]any{"id": w.ID, "title": w.Title, "engine": w.Engine, "tex": w.Tex, "ready": w.ready(), "state": s.home.readState(w.ID)}, nil, nil
		}),
		"fetchInitial": on(func(s *server, id int64, a workArg) (any, []byte, error) {
			w, err := s.home.work(a.Work)
			if err != nil {
				return nil, nil, err
			}
			return map[string]bool{"ok": true}, nil, w.fetchInitial(s.ctx, func(t string) { s.progress(id, t) })
		}),
		"read": on(func(s *server, _ int64, a workArg) (any, []byte, error) {
			w, err := a.open(s.home)
			if err != nil {
				return nil, nil, err
			}
			text, hash, err := w.readTex()
			if err != nil {
				return nil, nil, err
			}
			return map[string]any{"text": text, "hash": hash, "draft": w.readDraft(), "files": w.sources()}, nil, nil
		}),
		"hash": on(func(s *server, _ int64, a workArg) (any, []byte, error) {
			w, err := a.open(s.home)
			if err != nil {
				return nil, nil, err
			}
			_, hash, err := w.readTex()
			return map[string]string{"hash": hash}, nil, err
		}),
		"save": on(func(s *server, _ int64, a struct {
			workArg
			Text  string `json:"text"`
			Base  string `json:"base"`
			Force bool   `json:"force"`
		}) (any, []byte, error) {
			w, err := a.open(s.home)
			if err != nil {
				return nil, nil, err
			}
			hash, err := w.saveTex(a.Text, a.Base, a.Force)
			return map[string]string{"hash": hash}, nil, err
		}),
		"draft": on(func(s *server, _ int64, a struct {
			workArg
			Text string `json:"text"`
			Base string `json:"base"`
		}) (any, []byte, error) {
			w, err := a.open(s.home)
			if err != nil {
				return nil, nil, err
			}
			return true, nil, w.writeDraft(a.Text, a.Base)
		}),
		"dropDraft": on(func(s *server, _ int64, a workArg) (any, []byte, error) {
			w, err := a.open(s.home)
			if err != nil {
				return nil, nil, err
			}
			return true, nil, w.dropDraft()
		}),
		"state": on(func(s *server, _ int64, a struct {
			workArg
			State json.RawMessage `json:"state"`
		}) (any, []byte, error) {
			w, err := s.home.work(a.Work)
			if err != nil {
				return nil, nil, err
			}
			last, _ := json.Marshal(map[string]string{"id": w.ID})
			s.home.writeState("_last", last) // id は「_」で始められないため、作品と衝突しない
			return true, nil, s.home.writeState(w.ID, a.State)
		}),
		"compile": on(func(s *server, id int64, a struct {
			workArg
			Engine string `json:"engine"`
		}) (any, []byte, error) {
			w, err := s.home.work(a.Work)
			if err != nil {
				return nil, nil, err
			}
			ctx, cancel := context.WithTimeout(s.ctx, 15*time.Minute)
			defer cancel()
			s.cmu.Lock()
			if s.cancel != nil {
				s.cmu.Unlock()
				return nil, nil, fail("busy", "すでに組版中です。")
			}
			s.cancel = cancel
			s.cmu.Unlock()
			defer func() { s.cmu.Lock(); s.cancel = nil; s.cmu.Unlock() }()
			r, err := w.compile(ctx, a.Engine, func(t string) { s.progress(id, t) })
			return r, nil, err
		}),
		"stop": on(func(s *server, _ int64, _ none) (any, []byte, error) {
			s.cmu.Lock()
			defer s.cmu.Unlock()
			if s.cancel != nil {
				s.cancel()
			}
			return true, nil, nil
		}),
		"publishFailed": on(func(s *server, _ int64, a workArg) (any, []byte, error) {
			w, err := s.home.work(a.Work)
			if err != nil {
				return nil, nil, err
			}
			return true, nil, w.publishFailed()
		}),
		"clean": on(func(s *server, _ int64, a workArg) (any, []byte, error) {
			w, err := s.home.work(a.Work)
			if err != nil {
				return nil, nil, err
			}
			return true, nil, w.clean()
		}),
		"log": on(func(s *server, _ int64, a workArg) (any, []byte, error) {
			w, err := s.home.work(a.Work)
			if err != nil {
				return nil, nil, err
			}
			return map[string]string{"log": w.readLog()}, nil, nil
		}),
		"pdf": on(func(s *server, _ int64, a struct {
			workArg
			Have string `json:"have"`
		}) (any, []byte, error) {
			w, err := s.home.work(a.Work)
			if err != nil {
				return nil, nil, err
			}
			m := w.previewMeta()
			if m == nil {
				return map[string]any{"gen": ""}, nil, nil
			}
			m.Fresh = w.fresh(m)
			if m.Gen == a.Have {
				return m, nil, nil
			}
			b, err := os.ReadFile(w.previewFile(m.Gen, ".pdf"))
			if err != nil {
				return map[string]any{"gen": ""}, nil, nil
			}
			return m, b, nil
		}),
		"syncView": on(func(s *server, _ int64, a struct {
			workArg
			Gen  string `json:"gen"`
			Line int    `json:"line"`
		}) (any, []byte, error) {
			st, w, err := s.synctex(a.Work, a.Gen)
			if err != nil {
				return nil, nil, err
			}
			if w, err = w.withFile(a.File); err != nil {
				return nil, nil, err
			}
			line, boxes := st.view(w.src(), a.Line)
			return map[string]any{"line": line, "boxes": boxes}, nil, nil
		}),
		"syncEdit": on(func(s *server, _ int64, a struct {
			workArg
			Gen  string  `json:"gen"`
			Page int     `json:"page"`
			X    float64 `json:"x"`
			Y    float64 `json:"y"`
		}) (any, []byte, error) {
			st, w, err := s.synctex(a.Work, a.Gen)
			if err != nil {
				return nil, nil, err
			}
			file, line, ok := st.edit(a.Page, a.X, a.Y)
			return map[string]any{"found": ok, "file": file, "line": line, "main": file == w.Tex}, nil, nil
		}),
		"refresh": on(func(s *server, id int64, a workArg) (any, []byte, error) {
			w, err := s.home.work(a.Work)
			if err != nil {
				return nil, nil, err
			}
			s.progress(id, "GitHub の最新版を取得しています")
			pulled, lost, err := w.overwrite(s.ctx, nil)
			return map[string]any{"pulled": append([]string{}, pulled...), "lost": lost}, nil, err
		}),
		"upload": on(func(s *server, id int64, a workArg) (any, []byte, error) {
			w, err := s.home.work(a.Work)
			if err != nil {
				return nil, nil, err
			}
			r, err := w.update(s.ctx, func(t string) { s.progress(id, t) })
			return r, nil, err
		}),
		"resolve": on(func(s *server, id int64, a struct {
			workArg
			Choice string `json:"choice"`
		}) (any, []byte, error) {
			w, err := s.home.work(a.Work)
			if err != nil {
				return nil, nil, err
			}
			return true, nil, w.resolve(s.ctx, a.Choice)
		}),
		"notes": on(func(s *server, _ int64, a workArg) (any, []byte, error) {
			r, err := s.home.notesList(a.Work)
			return r, nil, err
		}),
		"noteSave": on(func(s *server, _ int64, a struct {
			Doc json.RawMessage `json:"doc"`
		}) (any, []byte, error) {
			r, err := s.home.noteSave(a.Doc)
			return r, nil, err
		}),
		"notesSync": on(func(s *server, _ int64, a struct {
			Quiet bool `json:"quiet"`
		}) (any, []byte, error) {
			r, err := s.home.notesSync(context.WithoutCancel(s.ctx), a.Quiet) // タブを閉じても、書いたコメントは送り終える
			return r, nil, err
		}),
		"fullRefresh": on(func(s *server, id int64, _ none) (any, []byte, error) {
			r, err := s.home.fullRefresh(s.ctx, func(t string) { s.progress(id, t) })
			return r, nil, err
		}),
		"upgradeCheck": on(func(s *server, _ int64, _ none) (any, []byte, error) {
			r, err := s.home.upgradeCheck(s.ctx)
			return r, nil, err
		}),
		"upgradeContents": on(func(s *server, _ int64, a struct {
			Contents string `json:"contents"`
		}) (any, []byte, error) {
			return true, nil, s.home.upgradeContents(s.ctx, a.Contents)
		}),
		"upgrade": on(func(s *server, id int64, a struct {
			Version string `json:"version"`
		}) (any, []byte, error) {
			return true, nil, s.home.upgrade(s.ctx, a.Version, func(t string) { s.progress(id, t) })
		}),
		"openFolder": on(func(s *server, _ int64, a struct {
			workArg
			Kind string `json:"kind"`
		}) (any, []byte, error) {
			w, err := s.home.work(a.Work)
			if err != nil {
				return nil, nil, err
			}
			dir := map[string]string{"work": w.Dir(), "backup": w.dataDir("backups"), "conflict": w.dataDir("conflicts"), "config": s.home.path("config")}[a.Kind]
			if dir == "" {
				return nil, nil, fail("badargs", "フォルダーの種類が正しくありません。")
			}
			os.MkdirAll(dir, 0o755)
			return true, nil, openInExplorer(dir)
		}),
		"environment": on(func(s *server, _ int64, _ none) (any, []byte, error) {
			return map[string]string{"text": environmentReport(s.home)}, nil, nil
		}),
	}
}

func (s *server) synctex(work, gen string) (*syncTeX, *Work, error) {
	w, err := s.home.work(work)
	if err != nil {
		return nil, nil, err
	}
	m := w.previewMeta()
	if m == nil || m.Gen != gen {
		return nil, nil, fail("stale", "表示中のPDFが最新ではありません。もう一度組版してください。")
	}
	s.smu.Lock()
	defer s.smu.Unlock()
	if s.st == nil || s.stGen != work+"/"+gen {
		st, err := loadSyncTeX(w.previewFile(gen, ".synctex.gz"), w.ID, w.projectFiles())
		if err != nil && m.Engine == "uplatex" && errors.Is(err, os.ErrNotExist) {
			return nil, nil, &AppError{Code: "nosynctex", Msg: "この作品では原稿とPDFの対応位置へ移動できません（MiKTeX の upLaTeX が SyncTeX の指定に対応していないため）。", Detail: err.Error()}
		}
		if err != nil {
			return nil, nil, &AppError{Code: "nosynctex", Msg: "SyncTeXデータがありません。もう一度組版してください。", Detail: err.Error()}
		}
		s.st, s.stGen = st, work+"/"+gen
	}
	return s.st, w, nil
}
