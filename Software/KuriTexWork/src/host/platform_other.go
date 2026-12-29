//go:build !windows

package main

import (
	"errors"
	"os"
	"os/exec"
	"syscall"
)

// 開発・自動テスト用（配布対象は Windows 版）
const exeExt = ""

func hideWindow(cmd *exec.Cmd) { cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true} }
func killTree(cmd *exec.Cmd) error {
	return syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL)
}
func tryLock(f *os.File) bool {
	return syscall.Flock(int(f.Fd()), syscall.LOCK_EX|syscall.LOCK_NB) == nil
}
func openInExplorer(string) error { return nil }
func gitCandidates() []string     { return nil }
func texCandidates() []string     { return nil }
func install() error              { return errors.New("Windows 専用です") }
func uninstall() error            { return errors.New("Windows 専用です") }
