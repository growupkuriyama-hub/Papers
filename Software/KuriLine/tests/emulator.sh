#!/usr/bin/env bash
# GitHub Actions 上でエミュレータを起動する。使い方: emulator.sh [API レベル]（既定は Android 14 の 34）
set -euo pipefail
echo 'KERNEL=="kvm", GROUP="kvm", MODE="0666", OPTIONS+="static_node=kvm"' | sudo tee /etc/udev/rules.d/99-kvm4all.rules >/dev/null
sudo udevadm control --reload-rules && sudo udevadm trigger --name-match=kvm
export PATH="$ANDROID_HOME/cmdline-tools/latest/bin:$ANDROID_HOME/platform-tools:$ANDROID_HOME/emulator:$PATH"
export ANDROID_AVD_HOME="$HOME/.android/avd"; mkdir -p "$ANDROID_AVD_HOME"
[ -z "${GITHUB_PATH:-}" ] || echo "$ANDROID_HOME/platform-tools" >> "$GITHUB_PATH"
img="system-images;android-${1:-34};google_apis;x86_64"
yes | sdkmanager --licenses >/dev/null 2>&1 || true
sdkmanager --install emulator platform-tools "$img" >/dev/null
echo no | avdmanager create avd -n k -k "$img" -d pixel_6 --force >/dev/null
nohup emulator -avd k -no-window -no-audio -no-boot-anim -no-snapshot -gpu swiftshader_indirect -memory 3072 -cores 4 >/tmp/emulator.log 2>&1 &
sleep 15; kill -0 $! || { cat /tmp/emulator.log; exit 1; }
timeout 300 adb wait-for-device || { tail -50 /tmp/emulator.log; exit 1; }
timeout 600 bash -c 'until [ "$(adb shell getprop sys.boot_completed 2>/dev/null | tr -d "\r")" = 1 ]; do sleep 3; done'
adb shell 'settings put global hide_error_dialogs 1; settings put global window_animation_scale 0; settings put global transition_animation_scale 0; settings put global animator_duration_scale 0; input keyevent 82'
sleep 45 # 起動直後の重い処理が落ち着くまで待つ
adb shell dumpsys package com.google.android.webview | grep -m1 versionName || true
