# KuriTexWork v1.2.0 操作説明書

GitHub に接続できて、Chrome の複数タブで作品ごとに開ける、TeXworks 風の執筆環境です。
導入方法は `INSTALL_JA.md` をご覧ください。

## 日常の使い方

1. ブックマークか拡張機能のアイコンから作品を開く（前回中断した画面に戻ります）
2. 書く
3. 緑色のボタンか `Ctrl+Enter` で組版（自動でローカル保存されます）
4. `Ctrl+クリック` で原稿と PDF を往復
5. GitHub に反映したいときだけ「Up決定🔥」を押す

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

## コメント💬（スマホ版と同期）

PDF の文字を選ぶと出る「💬 コメント」で、その場所にメモできます。ツールバーの「💬」で一覧を開き、ページや作品全体へのメモ、返信、編集、解決済みの操作ができます。`Ctrl+Enter` で保存します。

- 原稿や PDF は変わりません。コメントは非公開の `KuriTexWork-Comments` リポジトリに自動で同期します
- 通信できないときはこの PC に保存し、次の同期で送ります
- PDF が変わったら、選んだ文章を手がかりに場所を探し直します。見つからないものは「位置不明」として一覧に残ります

## 「リフレッシュ✨」と「Up決定🔥」

「リフレッシュ✨」は、開いている作品を GitHub の最新版で上書きし、続けて組版して PDF も新しくします（1.9.1 から）。送信はしません。

- 統合はしません。**GitHub に送っていない変更も上書きします。** 残したい変更は、先に「Up決定🔥」で送ってください
- 上書きした未送信の内容は `data\backups\（作品の id）\上書き前\（日時）` に残ります。画面の「控えを開く」から開けます
- PC だけにある新しいファイルは残ります

「Up決定🔥」は以下のとおり最新の状態を確認してから送信します。競合解消後は必要に応じて再度押してください。

押したときだけ通信します。原稿の自動のコミットや送信はありません。

| 状況 | 動作 |
|---|---|
| こちらだけ変更 | 作品フォルダーの変更だけを1コミットで送信 |
| GitHub だけ変更 | ローカルへ取り込み（取り込み前の原稿はバックアップ） |
| 双方が別の箇所を変更 | 両方を残して統合 |
| 双方が同じ箇所を変更 | **何も変更せず**に知らせ、進め方を選べる。双方の内容は「競合の控え」に保存 |

- 送信するのは対象フォルダーの原稿・図版だけです。`main.pdf` と補助ファイル（.aux .log .synctex.gz など）は送りません。`main.pdf` は従来どおり GitHub Actions が作ります。
- force push の機能はありません。送信直前に「対象フォルダー以外が変わらないこと」を確認し、違えば中止します。
- ローカルで誤って消したファイルは、次の「リフレッシュ✨」で GitHub から戻ります。GitHub 側のファイルを消す機能はありません。

## 「全刷新」（PC にあるものを、まとめて最新版に）

メニューの右端、白紙のアイコンの付いたボタンです。KuriTexWork の原稿と、PC の2つのフォルダーを GitHub の最新版で上書きします。

**2つのフォルダー**: `C:\Users\（ユーザー名）\Documents\GitHub` の `Papers` と `Research-Library` で、次の操作をまとめて行います。

```
git fetch --no-tags origin main
git reset --hard origin/main
```

- 確認画面は出ず、すぐに上書きします。**未コミットの変更と、GitHub に送っていないコミットは失われます。** 上書きした件数は、終わった後に下のステータスバーへ表示します
- GitHub に登録していない無関係なファイルは残ります

**KuriTexWork の原稿**（`KuriTexWork\works`、1.9.0 から）: この PC で一度でも開いた全作品のうち、GitHub と違うものだけを上書きします。

- 「リフレッシュ✨」と同じく、統合はしません。**GitHub に送っていない変更も上書きします。** 残したい変更は、先に「Up決定🔥」で送ってください
- 上書きした未送信の内容は `data\backups\（作品の id）\上書き前\（日時）` に残ります。画面の「控えを開く」から開けます
- PC だけにある新しいファイルは残ります。送信はしません
- PDF は、開いている作品ならその場で、ほかの作品なら次に開いたときに、自動で組版して新しくします
- ほかのタブで開いている作品は、そのタブに戻ったときに新しい内容になります。未保存の編集があれば、どちらを使うか選べます

## 「GrowUp🌱」（KuriTexWork 本体の更新）

原稿の「Up決定🔥」とは別のボタンです。**原稿・GitHub 未同期の変更・バックアップ・作品設定・表示位置には触れません。**

押すと次の順に進みます。自動では動きません。

1. 公式の置き場所（https://github.com/growupkuriyama-hub/Papers/tree/main/Software/KuriTexWork ）の正式版を確認し、今の版と比べる
2. 新しければ変更点を表示し、確認を求める
3. 取得して検証する（全ファイルの SHA-256、版番号、拡張機能の ID、新しい補助プログラムの試運転）
4. 今の版を控えてから、拡張機能と補助プログラムの両方を入れ替える
5. 開いていたタブを自動で開き直し、結果を知らせる（Chrome の再起動は不要）

検証に1つでも通らなければ、今の版のまま何も変えません。入れ替えの途中で失敗したときは自動で元に戻します。
更新後に不具合があった場合は、`C:\Users\（ユーザー名）\KuriTexWork\restore-previous.bat` を実行し、`chrome://extensions` で KuriTexWork の丸い矢印を押すと、1つ前の版に戻ります。

真正性は「更新元をこの場所だけに固定し、GitHub と暗号化通信すること」で確保しています。電子署名はありません。つまり、**Papers リポジトリに書き込める人は新しい版を配れます**。GitHub の2段階認証を有効にし、書き込み権限を他の人に渡さないでください。

## 作品の追加方法

作品一覧の正本は GitHub の `Software/KuriTexWork/config/contents.json` です。ここが変わると、**「GrowUp🌱」を押すだけで届きます**（本体の版を上げる必要も、ビルドも不要です）。ChatGPT や Claude に次のように頼んでください。

> growupkuriyama-hub/Papers の Software/KuriTexWork の「コンテンツ」に、（リポジトリとフォルダー）を「（表示名）」で追加してください。変更するのは config/contents.json だけです。

このPCだけで使う作品は、`C:\Users\（ユーザー名）\KuriTexWork\config\contents.json` に同じ形で書けます。このファイルはバージョン更新で書き換わりません。同じ `id` が両方にあるときは GitHub の内容が使われます。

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
書き間違えた項目は画面に日本語で表示され、ほかの作品には影響しません。

## データの場所（C:\Users\（ユーザー名）\KuriTexWork）

| 場所 | 内容 |
|---|---|
| `works\kanazawa\` | 作業用の原稿と図版。TeXworks で直接開いても構いません（同時に編集すると、保存時に知らせます） |
| `data\backups\kanazawa\` | 保存前の原稿の控え（5分間隔、直近100世代＋それ以前は1日1つ） |
| `data\drafts\` | 編集中の未保存内容（約1秒ごと）。強制終了後も次回自動で復元 |
| `data\conflicts\kanazawa\` | 競合時の双方の内容 |
| `config\contents.json` | このPCだけの追加作品と、TeX・Git の場所の指定 |
| `extension\contents.json` | GitHub から届いた作品一覧（直接編集しない） |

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
- 外部サーバー・テレメトリー・CDN は使いません。通信は「初回取得」「リフレッシュ✨」「Up決定🔥」「GrowUp🌱」「全刷新」とコメントの同期の GitHub だけです。例外として、MiKTeX での組版中に足りないパッケージがあれば、MiKTeX がその分だけを MiKTeX の配布元から取得します（そろっていれば通信しません。原稿は送りません）

## 既知の制約

1. 原稿欄に一度に開けるのは1ファイルです。`\input` などで分かれた原稿は、組版エンジンの右の欄で切り替えます。PDF の Ctrl+クリックでは、該当のファイルが自動で開きます。切り替えるとき、編集は保存されます（Ctrl+Z の履歴は引き継ぎません）
2. TeXworks の「スクリプト」「新規作成」「テンプレート」「スペルチェック」はありません
3. shell-escape が必要なもの（minted、EPS の自動変換など）は組版できません。EPS は PDF に変換してください
4. Git LFS で管理された図版は取得できません
5. 組版でエラーが1つでもあれば直前の正常な PDF を残します。エラー欄の「このままPDFを表示」で、その状態の PDF も見られます
6. 組版中の `Ctrl+S` は、組版が終わってから保存されます（その間の内容は下書きに残ります）
7. デベロッパー モードの拡張機能のため、Chrome が起動時に注意を表示することがあります
8. Git Credential Manager の GitHub 許可は、リポジトリ全般への権限を求めます。範囲を絞りたい場合は、対象リポジトリだけの Fine-grained トークンを GitHub で作り、サインイン画面の「Token」で入力してください

## GitHub が正本です

| 内容 | 場所（`Software/KuriTexWork`） |
|---|---|
| ソースコード | `src/` |
| 作品一覧と各作品の設定 | `config/contents.json` |
| 開発仕様書 | `SPEC_JA.md` |
| バージョン履歴 | `CHANGELOG_JA.md` |
| 配布するプログラム | `extension/`・`native-host/`・`release.json` |

原稿そのものは各作品のリポジトリが保管場所で、「Up決定🔥」ボタンで同期します。

## 正式版の登録方法（改良を頼むとき）

このフォルダー（`Software/KuriTexWork`）が、ソース兼・配布元です。`release.json` が「正式版の登録証」で、これを作り直して push したときだけ「GrowUp🌱」に現れます。ソースを直しただけでは配布されません。

**ChatGPT や Claude への頼み方（例）**

> https://github.com/growupkuriyama-hub/Papers の Software/KuriTexWork を改良してください。内容は「○○」。SPEC_JA.md を読み、README_JA.md の「正式版の登録方法」に従って次の版を正式版として登録してください。変更は Software/KuriTexWork 配下だけにしてください。

**作業手順（AI・開発者向け）**

1. `src/web/src`・`src/web/static`（画面）、`src/host`（補助プログラム）を直す。仕様が変わるときは `SPEC_JA.md` も直す。**作品の追加・変更だけなら `config/contents.json` を直して push するだけでよく、以下は不要**。`extension/` は生成物なので直接編集しない
2. 版番号を3か所そろえて上げる: `src/host/main.go` の `version`、`src/web/static/manifest.json` の `version`、`CHANGELOG_JA.md` の先頭に `## 1.2.1（日付）` の項。箇条書き（`- `）が更新画面に表示される
3. `src/build.sh`（Windows は `src\build.bat`）を実行する。`extension/`、`native-host/bin/kuritexwork-host.exe`、`LICENSES/npm`、`release.json` が作り直される。Node.js 22 以降と Go 1.27 以降が必要
4. 試験する: `cd src/host && go test ./...`。ブラウザ試験は `tests/e2e/run.mjs`・`upgrade.mjs`・`notes.mjs`（コメント。`src/common` を変えたら Android 版も版を上げてビルドする）、exe の試験は `tests/windows/wine_test.py`
5. 作り直したファイルを**すべて一緒に** `main` へ push する。1つでも欠けたり変わったりすると、利用者側の検証で更新が止まる

**変えてはいけないもの**

- `src/web/static/manifest.json` の `key`（拡張機能の ID が変わり、ブックマークが使えなくなる。変えた版は更新時に拒否される）
- `.gitattributes`（改行が変換されると検証に通らなくなる）
- `src/host/upgrade.go` の更新元の場所、データの保存場所（`works`・`config`・`data`）と `contents.json` の既存項目
- `config/contents.json` の既存作品の `id`（変えると、そのPCの原稿・閲覧位置と結び付かなくなる）
- 版番号は必ず前より大きくする。不具合のある版を出した場合も、番号を戻さず、直した次の版を出す
