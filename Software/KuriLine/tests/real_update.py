#!/usr/bin/env python3
"""本番用アプリで、本物の GitHub Releases から更新する。使い方: real_update.py 古いAPK 古い版 新しい版"""
import sys, time
from device import adb, launch, sh, shot, tap, version, wait
PKG, (apk, old, new) = "io.github.growupkuriyama.kuriline", sys.argv[1:4]
GROW = "^GrowUp🌱 バージョン更新$"
adb("install", apk); sh(f"appops set {PKG} REQUEST_INSTALL_PACKAGES allow"); launch(PKG)
assert version(PKG) == old; tap("^KuriLine$"); wait(f"^v{old}$")
tap("同期対象管理"); tap("^追加$"); tap("相手やトークの名前", cls="EditText"); sh("input text Kakuu%sTaro"); tap("^登録$"); wait("Kakuu Taro"); tap("^閉じる$")
for n in range(6):  # Actions の共用回線は、GitHub の回数制限に当たることがある
    tap(GROW); got = wait("ダウンロードして更新|^閉じる$")
    if "ダウンロード" in got["text"]: break
    shot(f"retry{n}"); tap("^閉じる$"); time.sleep(120)
wait(f"更新先: v{new}"); shot("offer"); tap("ダウンロードして更新"); wait("^(Update|更新)$", pkg="packageinstaller", secs=180); shot("installer"); tap("^(Update|更新)$", pkg="packageinstaller")
for _ in range(90):
    if version(PKG) == new: break
    time.sleep(1)
assert version(PKG) == new; time.sleep(3); launch(PKG)
wait(f"v{old} から v{new}"); wait("同じであることを確認"); shot("updated"); tap("^閉じる$"); tap("^KuriLine$"); wait("同期対象: 1 件"); wait(f"^v{new}$"); shot("after")
print(f"本物の GitHub Releases から {old} → {new} に更新できました")
