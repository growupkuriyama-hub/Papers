// KuriTexWork ローカル補助プログラム（Chrome Native Messaging ホスト）
package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

const (
	version       = "1.10.2"
	hostName      = "com.kuritexwork.host"
	extensionID   = "apififlnmpgilpopjoefpaagagbgbplb"
	allowedOrigin = "chrome-extension://" + extensionID + "/"
)

func main() {
	if len(os.Args) > 1 {
		a := os.Args[1]
		if strings.HasPrefix(a, "chrome-extension://") {
			// Chrome が渡す接続元を、許可した拡張機能だけに限定する
			if a != allowedOrigin {
				fmt.Fprintln(os.Stderr, "origin not allowed")
				os.Exit(1)
			}
			h, err := homeFromExe()
			if err != nil {
				fmt.Fprintln(os.Stderr, err)
				os.Exit(1)
			}
			h.cleanOldHost()
			serve(h, os.Stdin, os.Stdout)
			return
		}
		switch a {
		case "--install":
			exitWith(install())
		case "--uninstall":
			exitWith(uninstall())
		case "--restore":
			exitWith(restorePrevious())
		case "--check":
			h, err := homeFromExe()
			if err != nil {
				exitWith(err)
			}
			fmt.Print(environmentReport(h))
			return
		case "--version":
			fmt.Println("KuriTexWork host " + version)
			return
		}
	}
	fmt.Println("KuriTexWork の補助プログラムです。Chrome から自動的に起動されます。")
	fmt.Println("インストールするには installer フォルダーの install.bat を実行してください。")
}

func exitWith(err error) {
	if err != nil {
		fmt.Println("\n[エラー] " + err.Error())
		os.Exit(1)
	}
	os.Exit(0)
}

// homeFromExe は <home>/app/kuritexwork-host.exe から <home> を求める。
func homeFromExe() (*Home, error) {
	exe, err := os.Executable()
	if err != nil {
		return nil, err
	}
	dir := filepath.Dir(exe)
	if filepath.Base(dir) != "app" {
		return nil, fmt.Errorf("補助プログラムがインストールされた場所にありません: %s", dir)
	}
	return &Home{Dir: filepath.Dir(dir)}, nil
}
