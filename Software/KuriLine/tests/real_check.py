#!/usr/bin/env python3
"""本番用アプリが、本物の GitHub Releases に届くかを確かめる。使い方: real_check.py 署名済みの本番用APK"""
import subprocess, sys, time
from device import adb, launch, sh, shot, tap, wait
PKG = "io.github.growupkuriyama.kuriline"
adb("install", "-r", sys.argv[1]); time.sleep(20)
print("CA", sh("ls /apex/com.android.conscrypt/cacerts 2>/dev/null | wc -l", check=False).strip(), sh("ls /system/etc/security/cacerts | wc -l", check=False).strip(), "時刻", sh("date").strip())
for h in ("api.github.com", "github.com", "release-assets.githubusercontent.com", "raw.githubusercontent.com"):
    out = subprocess.run(f"echo | openssl s_client -connect {h}:443 -servername {h} -showcerts 2>/dev/null | grep -E '^ *[0-9] s:|^ *i:'", shell=True, capture_output=True, text=True).stdout
    print("証明書", h, " | ".join(x.strip() for x in out.splitlines()), flush=True)
for n in range(5):  # Actions の共用回線は、回数制限に当たることがある
    launch(PKG); tap("^GrowUp🌱 バージョン更新$"); wait("^閉じる$|ダウンロードして更新", secs=120); shot(f"real{n}")
    print(adb("logcat", "-d", "-s", "KuriLine:W")[-3500:], flush=True)
    good = wait("すでに最新版です|新しい版があります|更新できませんでした")["text"]
    if "更新できません" not in good: print("本物の GitHub に届きました:", good); sys.exit()
    tap("^閉じる$"); time.sleep(60)
sys.exit("本物の GitHub に届きません")
