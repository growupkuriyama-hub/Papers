# KuriTexWork v1.0 操作説明書

GitHub に接続できて、Chrome の複数タブで作品ごとに開ける、TeXworks 風の執筆環境です。
導入方法は `INSTALL_JA.md` をご覧ください。

## 日常の使い方

1. ブックマークか拡張機能のアイコンから作品を開く（前回中断した画面に戻ります）
2. 書く
3. 緑色のボタンか `Ctrl+Enter` で組版（自動でローカル保存されます）
4. `Ctrl+クリック` で原稿と PDF を往復
5. GitHub に反映したいときだけ「更新」を押す

| 操作 | キー |
|---|---|
| 組版／中止 | `Ctrl+Enter`（`Ctrl+T` は Chrome の新規タブのため） |
| ローカル保存（GitHub には書き込まない） | `Ctrl+S` |
| 原稿 ⇔ PDF の対応位置へ | `Ctrl+クリック`、原稿側からは `Ctrl+'` も可 |
| 検索／次を検索／置換 | `Ctrl+F` ／ `Ctrl+G`・`F3` ／ `Ctrl+H` |
| PDF 内の検索 | PDF 側をクリックしてから `Ctrl+F`、または右上の虫めがね |
| 指定行へ移動 | `Alt+G` |
| 文字の大きさ・PDF の倍率 | それぞれの上で `Ctrl+ホイール` |

行番号・折り返し・コメントアウトは「フォーマット」、PDF だけ／原稿だけの表示や PDF の回転は「ウィンドウ」にあります。

## コンテンツ（作品の切り替え）

「コンテンツ」には登録した作品名だけが並びます。クリックで今のタブが切り替わり、`Ctrl+クリック` かホイールクリックで新しいタブに開きます。切り替え時、未保存の内容は自動でローカル保存されます。

同じ作品を2つ目のタブで開くと、そのタブは閲覧専用になります。「このタブで編集する」で編集権を移せます。

## 「更新」（GitHub との同期）

押したときだけ通信します。自動のコミットや送信はありません。

| 状況 | 動作 |
|---|---|
| こちらだけ変更 | 作品フォルダーの変更だけを1コミットで送信 |
| GitHub だけ変更 | ローカルへ取り込み（取り込み前の原稿はバックアップ） |
| 双方が別の箇所を変更 | 両方を残して統合 |
| 双方が同じ箇所を変更 | **何も変更せず**に知らせ、進め方を選べる。双方の内容は「競合の控え」に保存 |

- 送信するのは対象フォルダーの原稿・図版だけです。`main.pdf` と補助ファイル（.aux .log .synctex.gz など）は送りません。`main.pdf` は従来どおり GitHub Actions が作ります。
- force push の機能はありません。送信直前に「対象フォルダー以外が変わらないこと」を確認し、違えば中止します。
- ローカルで誤って消したファイルは、次の「更新」で GitHub から戻ります。GitHub 側のファイルを消す機能はありません。

## 作品の追加方法

`C:\Users\（ユーザー名）\KuriTexWork\config\contents.json` をメモ帳で開き、`contents` の中に1件足して保存します。Chrome の再起動は不要です。

```json
{
  "contents": [
    {
      "id": "kanazawa",
      "title": "金澤文法",
      "repository": "growupkuriyama-hub/Research-Library",
      "branch": "main",
      "directory": "Translations/01_kanazawa-formal-grammar",
      "tex": "main.tex",
      "pdf": "main.pdf",
      "engine": "pdflatex"
    },
    {
      "id": "shogatsu",
      "title": "いやな正月",
      "repository": "growupkuriyama-hub/リポジトリ名",
      "branch": "main",
      "directory": "フォルダー/の/場所",
      "tex": "main.tex",
      "pdf": "main.pdf",
      "engine": "lualatex"
    }
  ],
  "tools": { "texBin": "", "git": "" }
}
```

| 項目 | 意味 |
|---|---|
| `id` | URL と保存先に使う名前。半角の英小文字・数字・`-`・`_`。**後から変えない**でください |
| `title` | メニューとタブに出る作品名 |
| `repository` / `branch` | GitHub の「所有者/リポジトリ名」とブランチ（Private 可） |
| `directory` | リポジトリ内の作品フォルダー（`/` 区切り） |
| `tex` / `pdf` | 主原稿と、Actions が作る PDF の名前 |
| `engine` | `pdflatex`・`lualatex`・`xelatex`・`uplatex`（uplatex は dvipdfmx まで行う） |
| `tools` | 自動検出できないときだけ、TeX の bin フォルダーと git.exe の場所を書く。`\` ではなく `/` で区切る |

作品フォルダーと主原稿は、先に GitHub に置いておいてください。
ChatGPT や Claude には、この表と現在の contents.json を渡して「○○を追加して」と頼めば十分です。書き間違えた項目は画面に日本語で表示され、ほかの作品には影響しません。

## データの場所（C:\Users\（ユーザー名）\KuriTexWork）

| 場所 | 内容 |
|---|---|
| `works\kanazawa\` | 作業用の原稿と図版。TeXworks で直接開いても構いません（同時に編集すると、保存時に知らせます） |
| `data\backups\kanazawa\` | 保存前の原稿の控え（5分間隔、直近100世代＋それ以前は1日1つ） |
| `data\drafts\` | 編集中の未保存内容（約1秒ごと）。強制終了後も次回自動で復元 |
| `data\conflicts\kanazawa\` | 競合時の双方の内容 |
| `config\contents.json` | 作品の設定 |

「ファイル」メニューからも開けます。いずれも GitHub には送られません。

## 仕組みと、TeXworks との関係

TeXworks 本体の埋め込みは採用していません。拡張機能の画面に別アプリの窓を入れる公式な方法がなく、Windows の機能（SetParent）で無理に親子関係を作ると、双方の応答が連動して固まる危険があるためです（参考: Microsoft の Raymond Chen 氏の解説 https://devblogs.microsoft.com/oldnewthing/20130412-00/?p=4683 ）。

| 部分 | 方法 |
|---|---|
| 既存のものをそのまま利用 | ローカルの TeX（pdfLaTeX・LuaLaTeX・XeLaTeX・upLaTeX・dvipdfmx・BibTeX・biber・索引）、Git for Windows と Git Credential Manager |
| TeXworks の公開資料に合わせて再実装 | メニュー構成と日本語名、構文の配色、緑のボタン、行数表示、左右の画面、Ctrl+クリックの往復 |
| 既存部品の利用 | 編集欄 CodeMirror 6、PDF 表示 PDF.js |
| 独自に作成 | 補助プログラム（同期・保存・組版の管理、SyncTeX データの読み取り） |

SyncTeX は、組版時の `-synctex=1` で作られる座標データを読んで行と位置を求めます。長い段落（原稿では1行）の中のどこかは、SyncTeX が示した範囲に限って前後の文字で絞り込みます。

依頼書の例にある latexmk は使わず、必要な回数だけエンジンを直接動かします。補助ファイルが変わらなければ1回で終わり、Perl が不要で、リポジトリ内の `.latexmkrc`（任意の命令を書ける）を実行する心配もありません。

## 安全のための仕様

- 認証は Git Credential Manager に任せ、KuriTexWork はパスワードもトークンも扱わず、保存もしません
- 補助プログラムは、この拡張機能からの、決まった命令だけを受け付けます
- ファイル操作は作品フォルダー内に限定し、リンク等で外へ出る操作を拒否します
- TeX の外部コマンド実行（shell-escape）は常に無効です
- 外部サーバー・テレメトリー・CDN は使いません。通信は「初回取得」と「更新」の GitHub だけです

## 既知の制約

1. 1つのタブで編集できるのは主原稿（`tex`）だけです。`\input` した別ファイルは組版されますが、対応箇所がそこにある場合はファイル名と行番号を表示します
2. TeXworks の「スクリプト」「新規作成」「テンプレート」「スペルチェック」はありません
3. shell-escape が必要なもの（minted、EPS の自動変換など）は組版できません。EPS は PDF に変換してください
4. Git LFS で管理された図版は取得できません
5. 組版でエラーが1つでもあれば直前の正常な PDF を残します。エラー欄の「このままPDFを表示」で、その状態の PDF も見られます
6. 組版中の `Ctrl+S` は、組版が終わってから保存されます（その間の内容は下書きに残ります）
7. デベロッパー モードの拡張機能のため、Chrome が起動時に注意を表示することがあります
8. Git Credential Manager の GitHub 許可は、リポジトリ全般への権限を求めます。範囲を絞りたい場合は、対象リポジトリだけの Fine-grained トークンを GitHub で作り、サインイン画面の「Token」で入力してください

## ソースからのビルド（通常は不要）

Node.js 22 以降と Go 1.27 以降を入れ、`src\build.bat` を実行します。
