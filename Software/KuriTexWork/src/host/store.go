package main

import (
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"runtime"
	"strings"
	"time"
	"unicode/utf8"
)

const buildDir = "_ktwbuild" // 作業フォルダー内の組版用（GitHub へは送らない）

func (w *Work) Dir() string { return w.home.path("works", w.ID) }
func (w *Work) dataDir(kind string) string {
	return w.home.path("data", kind, w.ID)
}
func (w *Work) ready() bool {
	_, err := os.Stat(filepath.Join(w.Dir(), filepath.FromSlash(w.Tex)))
	return err == nil
}

// root は作業フォルダーの外へ出られないファイル操作口を返す。
// os.Root は「..」やシンボリックリンク・ジャンクションによる領域外アクセスを拒否する。
func (w *Work) root() (*os.Root, error) {
	fi, err := os.Lstat(w.Dir())
	if err != nil {
		return nil, fail("nolocal", "作品がまだローカルにありません。")
	}
	if !fi.IsDir() { // シンボリックリンク等
		return nil, fail("unsafe", "作業フォルダーがリンクになっているため開けません: %s", w.Dir())
	}
	return os.OpenRoot(w.Dir())
}

func hashOf(b []byte) string {
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}

func randHex() string {
	b := make([]byte, 6)
	rand.Read(b)
	return hex.EncodeToString(b)
}

// retry は、ウイルス対策ソフト等が一瞬ファイルを掴む Windows の事情に備えて再試行する。
func retry(f func() error) error {
	err := f()
	for i := 0; i < 20 && err != nil && runtime.GOOS == "windows" && !errors.Is(err, fs.ErrNotExist); i++ {
		time.Sleep(50 * time.Millisecond)
		err = f()
	}
	return err
}

// writeIn は一時ファイル→改名の順で書き、途中で落ちても元の内容が壊れないようにする。
func writeIn(r *os.Root, rel string, data []byte) error {
	if d := path.Dir(rel); d != "." {
		if err := r.MkdirAll(d, 0o755); err != nil {
			return err
		}
	}
	if fi, err := r.Lstat(rel); err == nil && !fi.Mode().IsRegular() {
		return fail("unsafe", "通常のファイルではないため書き込めません: %s", rel)
	}
	tmp := path.Join(path.Dir(rel), ".ktw-"+randHex()+".tmp")
	f, err := r.OpenFile(tmp, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0o644)
	if err != nil {
		return err
	}
	_, err = f.Write(data)
	if err == nil {
		err = f.Sync()
	}
	if e := f.Close(); err == nil {
		err = e
	}
	if err == nil {
		err = retry(func() error { return r.Rename(tmp, rel) })
	}
	if err != nil {
		r.Remove(tmp)
	}
	return err
}

// writeFile は KuriTexWork 自身の管理データ用の安全な書き込み。
func writeFile(name string, data []byte) error {
	if err := os.MkdirAll(filepath.Dir(name), 0o755); err != nil {
		return err
	}
	r, err := os.OpenRoot(filepath.Dir(name))
	if err != nil {
		return err
	}
	defer r.Close()
	return writeIn(r, filepath.Base(name), data)
}

func readIn(r *os.Root, rel string) ([]byte, error) {
	fi, err := r.Lstat(rel)
	if err != nil {
		return nil, err
	}
	if !fi.Mode().IsRegular() {
		return nil, fail("unsafe", "通常のファイルではないため読み込めません: %s", rel)
	}
	return r.ReadFile(rel)
}

func (w *Work) readTex() (text, hash string, err error) {
	r, err := w.root()
	if err != nil {
		return "", "", err
	}
	defer r.Close()
	b, err := readIn(r, w.src())
	if err != nil {
		var ae *AppError
		if errors.As(err, &ae) {
			return "", "", err
		}
		return "", "", &AppError{Code: "io", Msg: "原稿を読み込めません: " + w.src(), Detail: err.Error()}
	}
	if !utf8.Valid(b) {
		return "", "", fail("encoding", "原稿 %s が UTF-8 ではありません。壊さないよう、読み込みを中止しました。", w.src())
	}
	return string(b), hashOf(b), nil
}

func (w *Work) saveTex(text, base string, force bool) (string, error) {
	unlock, err := w.lock("files", 60*time.Second)
	if err != nil {
		return "", err
	}
	defer unlock()
	r, err := w.root()
	if err != nil {
		return "", err
	}
	defer r.Close()
	old, err := readIn(r, w.src())
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return "", &AppError{Code: "io", Msg: "原稿を確認できないため保存しませんでした。", Detail: err.Error()}
	}
	b := []byte(text)
	newHash := hashOf(b)
	if err == nil {
		h := hashOf(old)
		if h == newHash {
			w.dropDraft()
			return newHash, nil
		}
		if h != base && !force {
			return "", fail("changed", "原稿がほかの場所（別のタブやTeXworksなど）で変更されています。上書きせずに保存を中止しました。")
		}
		w.backup(old, force)
	}
	if err := writeIn(r, w.src(), b); err != nil {
		return "", &AppError{Code: "io", Msg: "原稿を保存できませんでした。編集内容は画面と自動バックアップに残っています。", Detail: err.Error()}
	}
	w.dropDraft()
	return newHash, nil
}

// ---- 下書き（未保存内容の自動バックアップ） ----

type draft struct {
	Text string `json:"text"`
	Base string `json:"base"`
	Time string `json:"time"`
}

func (w *Work) draftFile() string {
	name := w.ID
	if w.src() != w.Tex {
		name += "@" + strings.ReplaceAll(w.src(), "/", "@") // id に「@」は使えないので、ほかの作品と衝突しない
	}
	return w.home.path("data", "drafts", name+".json")
}

func (w *Work) writeDraft(text, base string) error {
	b, _ := json.Marshal(draft{text, base, time.Now().Format("2006-01-02 15:04:05")})
	return writeFile(w.draftFile(), b)
}

func (w *Work) readDraft() *draft {
	b, err := os.ReadFile(w.draftFile())
	if err != nil {
		return nil
	}
	var d draft
	if json.Unmarshal(b, &d) != nil {
		return nil
	}
	return &d
}

func (w *Work) dropDraft() error {
	err := retry(func() error { return os.Remove(w.draftFile()) })
	if errors.Is(err, fs.ErrNotExist) {
		return nil
	}
	return err
}

// ---- 画面の表示状態（カーソル位置・PDFの位置など） ----

func (h *Home) stateFile(name string) string { return h.path("data", "state", name+".json") }

func (h *Home) readState(name string) json.RawMessage {
	b, err := os.ReadFile(h.stateFile(name))
	if err != nil || !json.Valid(b) {
		return nil
	}
	return b
}

func (h *Home) writeState(name string, v json.RawMessage) error {
	if len(v) > 64<<10 || !json.Valid(v) {
		return fail("badargs", "表示状態が正しくありません。")
	}
	return writeFile(h.stateFile(name), v)
}

// ---- 世代バックアップ ----

func (w *Work) backup(old []byte, always bool) {
	if len(old) == 0 {
		return
	}
	dir := w.dataDir("backups")
	if w.src() != w.Tex { // 分割ファイルは、ファイルごとに世代を数える
		dir = filepath.Join(dir, "分割", filepath.FromSlash(strings.TrimSuffix(w.src(), ".tex")))
	}
	ext := path.Ext(w.src())
	var names []string
	list, _ := os.ReadDir(dir) // 名前順（＝時刻順）
	for _, e := range list {
		if len(e.Name()) > 15 && path.Ext(e.Name()) == ext {
			names = append(names, filepath.Join(dir, e.Name()))
		}
	}
	if n := len(names); n > 0 && !always {
		if t, err := time.ParseInLocation("20060102-150405", filepath.Base(names[n-1])[:15], time.Local); err == nil && time.Since(t) < 5*time.Minute {
			return
		}
	}
	base := strings.TrimSuffix(path.Base(w.src()), ext)
	name := filepath.Join(dir, time.Now().Format("20060102-150405.000")+"_"+base+ext)
	if writeFile(name, old) != nil {
		return
	}
	// 直近100世代と、それより前は1日1世代を残す
	names = append(names, name)
	day := ""
	for i, n := range names[:max(0, len(names)-100)] {
		d := filepath.Base(n)[:8]
		if d == day && i > 0 {
			os.Remove(n)
		}
		day = d
	}
}

// projectFiles は作業フォルダー内の通常ファイルを / 区切りの相対パスで返す。
func (w *Work) projectFiles() []string {
	var out []string
	filepath.WalkDir(w.Dir(), func(p string, d fs.DirEntry, err error) error {
		if err != nil || p == w.Dir() {
			return nil
		}
		if d.Name() == buildDir || strings.HasPrefix(d.Name(), ".") {
			if d.IsDir() {
				return filepath.SkipDir
			}
			return nil
		}
		if d.Type().IsRegular() {
			if rel, err := filepath.Rel(w.Dir(), p); err == nil {
				out = append(out, filepath.ToSlash(rel))
			}
		}
		return nil
	})
	return out
}

func (w *Work) lock(kind string, wait time.Duration) (func(), error) {
	dir := w.home.path("data", "locks")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return nil, err
	}
	f, err := os.OpenFile(filepath.Join(dir, w.ID+"."+kind+".lock"), os.O_CREATE|os.O_RDWR, 0o644)
	if err != nil {
		return nil, err
	}
	for end := time.Now().Add(wait); ; time.Sleep(50 * time.Millisecond) {
		if tryLock(f) {
			return func() { f.Close() }, nil
		}
		if time.Now().After(end) {
			f.Close()
			return nil, fail("busy", "同じ作品の処理が別のタブで実行中です。終わってからもう一度お試しください。")
		}
	}
}
