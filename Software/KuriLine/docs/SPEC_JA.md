# KuriLine 仕様

## 変えてはいけないもの

- パッケージ名 `io.github.growupkuriyama.kuriline` と本番の署名鍵（上書き更新ができなくなる）
- タグ `kuriline-v<版>`、配布物 `KuriLine-<版>.apk` と `KuriLine-<版>.json`、JSON の既存項目（入っている版が更新を見つけられなくなる）
- 左タブの URL `https://appassets.androidplatform.net/ktw/index.html`（保存済みの PDF・鍵・位置が見えなくなる）
- DB `kuriline.db`、設定 `settings`・`growup` の名前。表を変えるときは `Store.onUpgrade` と移行の試験を必ず足す

## 構成

| 部分 | 場所 |
|---|---|
| 二つのタブと下の帯 | `MainActivity.kt` |
| 左タブ（同梱した KuriTexWork） | `WebPane.kt`、画面は `../KuriTexWork/android` を `EMBED=1` でビルド |
| 右タブ | `LinePane.kt` |
| 更新 | `update/`（選ぶ `Release.kt`、取得 `Net.kt`、進行 `GrowUp.kt`） |
| 登録内容と設定 | `data/Store.kt` |

外部ライブラリは使っていない（AndroidX も不使用）。Kotlin の標準ライブラリだけ。

## GrowUp🌱

1. Releases を最後のページまで読み、下書き・プレリリース・他作品・配布物が揃わないものを除き、最大の版を選ぶ
2. JSON のパッケージ名・版・大きさ・SHA-256 の形式を確かめる。新旧は `versionCode` で決める
3. HTTPS で取得し、大きさと SHA-256 を確かめる。取得先はアプリが組み立て、応答の URL は使わない
4. APK 自身から、パッケージ名・版・署名証明書を読み、**今入っているアプリと同じ署名者か**を確かめる
5. Android の PackageInstaller に渡し、必ず本人の承認を求める。書き込む内容の SHA-256 をもう一度確かめる
6. 次の起動で、版と、登録内容・設定が更新前と同じかを確かめて知らせる

どこで失敗しても今の版のまま。認証情報は使わない。

## 左タブ

- ページから端末の機能を呼ぶ入口（`addJavascriptInterface`）を作らない
- 通信は `raw.githubusercontent.com` と `api.github.com` だけ。ほかは遮断し、外部リンクは普段のブラウザーで開く
- LINE の履歴、通知、署名鍵、Me同期のトークンを渡さない
- 読んでいる間は下の帯を隠す

## 右タブ

- 登録ゼロ、外部転送なしで始める。未実装のものは押せないようにし、対応予定の版を書く
- 自動バックアップと端末間の転送の対象から外す
- 診断やログに、実名と本文を出さない

## 予定

v0.2 共有で受け取った履歴の取り込みと表示 → v0.3 履歴出力の代行の実機検証 → v0.4 対象管理・差分・再開 → v0.5 非公開リポジトリへの同期（`Research-Library` への書き込みは、始める前に栗山さんに相談する）→ v1.0
