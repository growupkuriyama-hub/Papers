# KuriTexWork 開発仕様書

改良するとき（ChatGPT・Claude を含む）は、最初にこの文書を読むこと。作業手順は README_JA.md の「正式版の登録方法」、これまでの変更は CHANGELOG_JA.md にある。

## 1. 目的

「TeXworks に、GitHub 接続と Chrome のマルチタブを足したもの」。高機能 IDE にはしない。
TeXworks の簡潔さ・軽さ・操作感・外観を保つことを、機能の追加より優先する。

- 日常の執筆と組版はローカルで速く行う
- 緑のボタンで組版、Ctrl+クリックで原稿と PDF を往復
- 「リフレッシュ✨」は受信専用。GitHub への原稿送信は「Up決定🔥」だけ。競合解消後の自動送信は禁止
- 「GrowUp🌱」で KuriTexWork 自身を更新

## 2. 守ること（変更禁止）

1. **原稿を失わない。** 保存は一時ファイル→改名。外部変更・複数タブ・競合では黙って上書きしない。アプリの更新は `works/`・`data/`・`config/` を書き換えない
2. **「リフレッシュ✨、Up決定🔥」と「GrowUp🌱」を混ぜない。** 前者は原稿の同期、後者はソフトウェアと作品一覧の更新
3. GitHub への自動コミット・自動 push をしない。force push をしない。作品フォルダー以外を変更しない。作品フォルダー以外の中身を取得しない
4. `main.pdf` などの組版済み PDF と補助ファイルは push しない（GitHub Actions が作る）
5. 拡張機能の `key`（ID）、作品の `id`、データの保存場所を変えない
6. 認証は Git Credential Manager に任せ、トークンを扱わない・保存しない（例外: Android 版だけは、非公開の作品を読むための読み取り専用の鍵を端末内に保存してよい。2026-12-29 本人承認。詳細は `android/README_JA.md`）
7. 補助プログラムは列挙した命令だけを受け付ける。任意コマンドの実行手段を作らない。shell-escape は無効
8. 外部サーバー・テレメトリー・CDN を使わない

## 3. 作らないもの

VS Code 風の UI、常時表示のファイルツリー・サイドバー・ターミナル、ミニマップ、AI チャット・補完、大きな設定画面、アプリ内タブ、クラウド組版、会員登録、広告。

## 4. 画面

- メニュー: ファイル／編集／検索／フォーマット／タイプセット／コンテンツ／論文精読📖／ウィンドウ／ヘルプ
- ツールバー: 組版ボタン、エンジン選択、保存、元に戻す、やり直し、検索、リフレッシュ✨、GrowUp🌱、PDF の操作、右端に独立した淡いオレンジ色の Up決定🔥
- 左に原稿、右に PDF、下に1行のステータスバー。白地に黒文字、日本語
- 「コンテンツ」には登録済みの作品名だけを出す。Chrome の1タブ＝1作品。`editor.html?id=<id>` をブックマークできる
- 組版は Ctrl+Enter（Ctrl+T は Chrome のまま）。Chrome の標準ショートカットを無理に奪わない
- 日本語 IME の変換中は、原稿を外から書き換えない

## 5. 構成

| 部分 | 場所 | 役割 |
|---|---|---|
| Chrome 拡張機能（Manifest V3） | `src/web` | 画面。CodeMirror 6 と PDF.js |
| Windows 補助プログラム（Go、単体 exe） | `src/host` | ファイル、組版、SyncTeX、GitHub 同期、バージョン更新 |

両者は Native Messaging で通信する。1タブにつき1プロセス。応答は1通 1MB 未満に分割する。

| ソース | 内容 |
|---|---|
| `src/host/commands.go` | 受け付ける命令の一覧 |
| `src/host/config.go` | 作品一覧の読み込みと検査 |
| `src/host/store.go` | 保存・下書き・バックアップ・排他 |
| `src/host/compile.go` | 組版の繰り返し判定、エラーの日本語化 |
| `src/host/synctex.go` | SyncTeX の解析と双方向検索 |
| `src/host/gitsync.go` | 原稿の同期（base・remote・local の三者比較） |
| `src/host/upgrade.go` | バージョン更新と復元 |
| `src/web/src/main.js` | 画面全体の制御 |
| `src/web/src/editor.js`・`pdfview.js` | 原稿欄・PDF 欄 |

## 6. 利用者のPCの配置（`%USERPROFILE%\KuriTexWork`）

| 場所 | 内容 | バージョン更新 |
|---|---|---|
| `app\`・`extension\` | プログラムと公式の作品一覧 | 入れ替える |
| `config\contents.json` | このPCだけの作品、TeX・Git の場所 | 触れない |
| `works\<id>\` | 原稿の作業コピー | 触れない |
| `data\` | 下書き、バックアップ、表示状態、同期情報、1つ前の版 | 触れない（`previous-version` の控えを除く） |

## 7. バージョン更新

- 更新元は `growupkuriyama-hub/Papers` の `main`、`Software/KuriTexWork`（プログラムに固定）
- **作品一覧だけの変更:** `config/contents.json` を push するだけで届く。版は上げない。誤りが1件でもあれば取り込まない
- **プログラムの変更:** `release.json` の版が利用者の版より新しいときに届く。全ファイルの SHA-256、版番号、`key`、新しい exe の試運転を確認し、失敗したら元へ戻す
- どちらも、利用者がボタンを押して内容を確認した後にだけ行う

## 8. 今後の候補（未着手）

- `\input` した分割ファイルの編集（論文13日本語版などで必要）

## 9. 精読と執筆（1.4.0）

公式の正本は config/contents.json の contents 配列だけ。extension/contents.json は配布コピー。tag は content（既定）または reading。メニューは登録順。format が pdf なら repository・branch・directory・pdf を使い、GitHub の原典を別タブで開く。非公開原典はChromeで権限のあるアカウントにログインして読む。原典自体を配布物へ入れない。翻訳TeXを登録する場合は reading のまま format を省き、既存のTeX作品と同じ設定を与える。
公式一覧のタグは拡張が直接参照し、PC側だけの追加項目はコンテンツ扱い。ホストの差分判定は従来の項目で行うので、タグだけの変更は版を上げて配布する。
