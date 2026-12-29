package main

import (
	"context"
	"encoding/base64"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"runtime/debug"
	"sync"
)

const (
	maxRequest = 64 << 20
	// Chrome はホストからの 1 通を 1MB に制限しているため、大きな応答は分割する
	chunkSize = 600 << 10
)

// AppError は画面に日本語で表示するエラー。
type AppError struct {
	Code   string `json:"code"`
	Msg    string `json:"msg"`
	Detail string `json:"detail,omitempty"`
}

func (e *AppError) Error() string { return e.Msg }

func fail(code, format string, a ...any) *AppError {
	return &AppError{Code: code, Msg: fmt.Sprintf(format, a...)}
}

type request struct {
	ID   int64           `json:"id"`
	Cmd  string          `json:"cmd"`
	Args json.RawMessage `json:"args"`
}

type server struct {
	home *Home
	ctx  context.Context
	out  io.Writer
	wmu  sync.Mutex

	cmu    sync.Mutex
	cancel context.CancelFunc // 実行中の組版

	smu   sync.Mutex
	stGen string // 読み込み済み SyncTeX の世代
	st    *syncTeX
}

type handler func(s *server, id int64, args json.RawMessage) (any, []byte, error)

func serve(h *Home, in io.Reader, out io.Writer) {
	ctx, stop := context.WithCancel(context.Background())
	s := &server{home: h, ctx: ctx, out: out}
	var wg sync.WaitGroup
	for {
		var n uint32
		if err := binary.Read(in, binary.LittleEndian, &n); err != nil || n > maxRequest {
			break
		}
		buf := make([]byte, n)
		if _, err := io.ReadFull(in, buf); err != nil {
			break
		}
		var r request
		if err := json.Unmarshal(buf, &r); err != nil {
			continue
		}
		if inline[r.Cmd] {
			s.handle(r) // 受信順を保証する（保存・下書き）
			continue
		}
		wg.Add(1)
		go func() { defer wg.Done(); s.handle(r) }()
	}
	stop() // タブが閉じられたら、実行中の組版も止める
	wg.Wait()
}

func (s *server) handle(r request) {
	defer func() {
		if p := recover(); p != nil {
			s.reply(r.ID, nil, nil, &AppError{Code: "internal", Msg: "補助プログラム内部でエラーが発生しました。", Detail: fmt.Sprint(p) + "\n" + string(debug.Stack())})
		}
	}()
	f, ok := commands[r.Cmd]
	if !ok {
		s.reply(r.ID, nil, nil, fail("badcmd", "未対応の命令です: %s", r.Cmd))
		return
	}
	v, bin, err := f(s, r.ID, r.Args)
	s.reply(r.ID, v, bin, err)
}

func (s *server) write(v any) {
	b, err := json.Marshal(v)
	if err != nil {
		return
	}
	s.wmu.Lock()
	defer s.wmu.Unlock()
	binary.Write(s.out, binary.LittleEndian, uint32(len(b)))
	s.out.Write(b)
}

func (s *server) progress(id int64, text string) {
	s.write(map[string]any{"id": id, "progress": text})
}

func (s *server) chunks(id int64, kind string, data []byte) {
	for off := 0; off < len(data); off += chunkSize {
		end := min(off+chunkSize, len(data))
		s.write(map[string]any{"id": id, "chunk": kind, "data": base64.StdEncoding.EncodeToString(data[off:end])})
	}
}

func (s *server) reply(id int64, v any, bin []byte, err error) {
	if err != nil {
		var ae *AppError
		if !errors.As(err, &ae) {
			ae = &AppError{Code: "error", Msg: err.Error()}
		}
		s.write(map[string]any{"id": id, "error": ae})
		return
	}
	if len(bin) > 0 {
		s.chunks(id, "bin", bin)
	}
	body, _ := json.Marshal(v)
	if len(body) > chunkSize {
		s.chunks(id, "json", body)
		s.write(map[string]any{"id": id, "done": true})
		return
	}
	s.write(map[string]any{"id": id, "done": true, "result": json.RawMessage(body)})
}
