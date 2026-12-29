package main

import (
	"bufio"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"

	"golang.org/x/sys/windows"
	"golang.org/x/sys/windows/registry"
)

const (
	exeExt = ".exe"
	regKey = `Software\Google\Chrome\NativeMessagingHosts\` + hostName
)

func hideWindow(cmd *exec.Cmd) {
	cmd.SysProcAttr = &syscall.SysProcAttr{HideWindow: true, CreationFlags: windows.CREATE_NO_WINDOW}
}

func killTree(cmd *exec.Cmd) error {
	k := exec.Command(filepath.Join(os.Getenv("SystemRoot"), "System32", "taskkill.exe"), "/T", "/F", "/PID", strconv.Itoa(cmd.Process.Pid))
	hideWindow(k)
	if k.Run() != nil {
		return cmd.Process.Kill()
	}
	return nil
}

func tryLock(f *os.File) bool {
	return windows.LockFileEx(windows.Handle(f.Fd()), windows.LOCKFILE_EXCLUSIVE_LOCK|windows.LOCKFILE_FAIL_IMMEDIATELY, 0, 1, 0, &windows.Overlapped{}) == nil
}

func openInExplorer(dir string) error {
	return exec.Command(filepath.Join(os.Getenv("SystemRoot"), "explorer.exe"), dir).Start()
}

func gitCandidates() []string {
	var out []string
	for _, k := range []registry.Key{registry.CURRENT_USER, registry.LOCAL_MACHINE} {
		if r, err := registry.OpenKey(k, `SOFTWARE\GitForWindows`, registry.QUERY_VALUE); err == nil {
			if p, _, err := r.GetStringValue("InstallPath"); err == nil {
				out = append(out, filepath.Join(p, "cmd", "git.exe"))
			}
			r.Close()
		}
	}
	for _, e := range []string{"ProgramFiles", "ProgramW6432", "ProgramFiles(x86)"} {
		if d := os.Getenv(e); d != "" {
			out = append(out, filepath.Join(d, "Git", "cmd", "git.exe"))
		}
	}
	return append(out, filepath.Join(os.Getenv("LOCALAPPDATA"), "Programs", "Git", "cmd", "git.exe"))
}

func texCandidates() []string {
	var out []string
	mask, _ := windows.GetLogicalDrives()
	for i := 2; i < 26; i++ { // C: 以降の固定ドライブ
		root := string(rune('A'+i)) + `:\`
		p, _ := windows.UTF16PtrFromString(root)
		if mask&(1<<i) == 0 || windows.GetDriveType(p) != windows.DRIVE_FIXED {
			continue
		}
		out = append(out, newestFirst(root+`texlive\20*\bin\windows`)...)
		out = append(out, newestFirst(root+`texlive\20*\bin\win64`)...)
		out = append(out, newestFirst(root+`texlive\20*\bin\win32`)...)
		out = append(out, root+`w32tex\bin64`, root+`w32tex\bin`)
	}
	if d := os.Getenv("LOCALAPPDATA"); d != "" {
		out = append(out, d+`\Programs\MiKTeX\miktex\bin\x64`)
	}
	for _, e := range []string{"ProgramFiles", "ProgramW6432"} {
		if d := os.Getenv(e); d != "" {
			out = append(out, d+`\MiKTeX\miktex\bin\x64`)
		}
	}
	if d := os.Getenv("APPDATA"); d != "" {
		out = append(out, d+`\TinyTeX\bin\windows`, d+`\TinyTeX\bin\win32`)
	}
	return out
}

// ---- インストール ----

func copyFile(src, dst string) error {
	in, err := os.Open(src)
	if err != nil {
		return err
	}
	defer in.Close()
	if err := os.MkdirAll(filepath.Dir(dst), 0o755); err != nil {
		return err
	}
	out, err := os.Create(dst)
	if err != nil {
		return err
	}
	_, err = io.Copy(out, in)
	return errors.Join(err, out.Close())
}

func copyTree(src, dst string) error {
	return filepath.WalkDir(src, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, _ := filepath.Rel(src, p)
		if d.IsDir() {
			return os.MkdirAll(filepath.Join(dst, rel), 0o755)
		}
		return copyFile(p, filepath.Join(dst, rel))
	})
}

func installHome() (*Home, error) {
	u, err := os.UserHomeDir()
	if err != nil {
		return nil, err
	}
	return &Home{filepath.Join(u, "KuriTexWork")}, nil
}

func install() error {
	exe, err := os.Executable()
	if err != nil {
		return err
	}
	pkg := filepath.Dir(filepath.Dir(filepath.Dir(exe))) // <ZIP>/native-host/bin/xxx.exe
	if _, err := os.Stat(filepath.Join(pkg, "extension", "manifest.json")); err != nil {
		return errors.New("配布フォルダーが不完全です。ZIP をすべて展開してから install.bat を実行してください。")
	}
	h, err := installHome()
	if err != nil {
		return err
	}
	fmt.Println("KuriTexWork " + version + " をインストールします。")
	fmt.Println("インストール先: " + h.Dir)

	// 補助プログラム（使用中でも置き換えられるよう、旧版は改名して退避する）
	host := h.path("app", "kuritexwork-host.exe")
	os.Remove(host + ".old")
	if _, err := os.Stat(host); err == nil {
		os.Remove(host + ".old")
		if err := os.Rename(host, host+".old"); err != nil {
			return fmt.Errorf("旧版を置き換えられません。Chrome を終了してからやり直してください: %w", err)
		}
	}
	if err := copyFile(exe, host); err != nil {
		return err
	}
	os.Remove(host + ".old")

	// 拡張機能（場所を変えないので、更新しても同じ ID のまま使える）
	if err := os.RemoveAll(h.path("extension")); err != nil {
		return fmt.Errorf("拡張機能フォルダーを更新できません。Chrome を終了してからやり直してください: %w", err)
	}
	if err := copyTree(filepath.Join(pkg, "extension"), h.path("extension")); err != nil {
		return err
	}

	// 作品の設定は、既にあれば決して上書きしない
	conf := h.path("config", "contents.json")
	if _, err := os.Stat(conf); errors.Is(err, fs.ErrNotExist) {
		if err := copyFile(filepath.Join(pkg, "config", "contents.json"), conf); err != nil {
			return err
		}
	} else {
		fmt.Println("既存の作品設定をそのまま使います: " + conf)
	}

	mf := h.path("app", hostName+".json")
	b, _ := json.MarshalIndent(map[string]any{
		"name": hostName, "description": "KuriTexWork", "path": "kuritexwork-host.exe",
		"type": "stdio", "allowed_origins": []string{allowedOrigin},
	}, "", "  ")
	if err := os.WriteFile(mf, b, 0o644); err != nil {
		return err
	}
	k, _, err := registry.CreateKey(registry.CURRENT_USER, regKey, registry.SET_VALUE)
	if err != nil {
		return err
	}
	defer k.Close()
	if err := k.SetStringValue("", mf); err != nil {
		return err
	}

	// ZIP を消した後でもアンインストールできるようにする（実行中の自分自身は消せないため、一時フォルダーに写して実行）
	bat := "@echo off\r\nchcp 65001 >nul\r\ncopy /y \"%~dp0app\\kuritexwork-host.exe\" \"%TEMP%\\ktw-uninstall.exe\" >nul\r\n\"%TEMP%\\ktw-uninstall.exe\" --uninstall\r\ndel \"%TEMP%\\ktw-uninstall.exe\"\r\npause\r\n"
	if err := os.WriteFile(h.path("uninstall.bat"), []byte(bat), 0o644); err != nil {
		return err
	}
	for _, d := range []string{"README_JA.md", "INSTALL_JA.md"} {
		copyFile(filepath.Join(pkg, d), h.path("docs", d))
	}

	fmt.Println("\n---- 動作環境 ----")
	fmt.Print(environmentReport(h))
	fmt.Println("\n---- 残りの手順 ----")
	fmt.Println("1. Chrome のアドレス欄に chrome://extensions と入力")
	fmt.Println("2. 右上の「デベロッパー モード」をオン")
	fmt.Println("3. 「パッケージ化されていない拡張機能を読み込む」で、次のフォルダーを選択")
	fmt.Println("     " + h.path("extension"))
	fmt.Println("   （更新の場合は、KuriTexWork の丸い矢印「再読み込み」を押すだけ）")
	fmt.Println("\nインストールが完了しました。この ZIP の展開フォルダーは削除して構いません。")
	return nil
}

func uninstall() error {
	h, err := installHome()
	if err != nil {
		return err
	}
	fmt.Println("KuriTexWork をアンインストールします。")
	fmt.Println("原稿・設定・バックアップは削除しません: " + h.Dir)
	fmt.Print("続けますか？ (y/N): ")
	s, _ := bufio.NewReader(os.Stdin).ReadString('\n')
	if !strings.EqualFold(strings.TrimSpace(s), "y") {
		fmt.Println("中止しました。")
		return nil
	}
	if err := registry.DeleteKey(registry.CURRENT_USER, regKey); err != nil && !errors.Is(err, registry.ErrNotExist) {
		return err
	}
	for _, d := range []string{"extension", "app"} {
		if err := os.RemoveAll(h.path(d)); err != nil {
			return fmt.Errorf("Chrome を終了してからやり直してください: %w", err)
		}
	}
	fmt.Println("\n完了しました。Chrome の chrome://extensions で KuriTexWork を「削除」してください。")
	fmt.Println("原稿も不要な場合は、内容を確認のうえ次のフォルダーを手で削除してください: " + h.Dir)
	return nil
}
