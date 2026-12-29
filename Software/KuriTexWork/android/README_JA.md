# KuriTexWork Android 版（閲覧とコメント）

登録作品の PDF を Android の Chrome で読むためのアプリです。原稿の編集・組版はできません。思いついたことはコメントとして書き残せ、PC 版と同期します。Windows 版とは独立していて、互いの版や動作に影響しません。

## 使い方

- 作品名を押すと PDF を取得して開きます。一度開いた PDF は通信なしで読め、前に読んだ位置から始まります
- 2本指で拡大・縮小。ページ番号を押すと、指定したページへ移動します
- **ファイル更新✨**: 開いている PDF を GitHub の最新版に取り直します
- **GrowUp🌱（バージョン更新）**: アプリ本体と作品一覧を更新します。押したときだけ動き、全ファイルの SHA-256 が合わなければ今の版のままです。保存済みの PDF と読んだ位置には触れません

## コメント

- 右下の「💬」を押してから PDF をタップすると、その場所に吹き出しが出て書けます。画面は切り替わらず、スクロールも拡大もそのままできます
- 続けて別の場所をタップすると、書いた分は保存されます。「💬」をもう一度押すと終わります
- 付いている印をタップすると、吹き出しで読めて、返信・編集・解決済みの操作ができます
- 文字を長押しで選んで「💬 コメント」を押すと、選んだ文章に書けます。作品全体へのメモは「💬」→「一覧」から書けます
- 鍵がなくても端末に保存できます。「💬」を押すと出る「鍵を登録」から**コメント用の鍵**を1回登録すると、PC 版と同期します。圏外で書いた分は、つながったときに送ります
- コメント用の鍵は `KuriTexWork-Comments` だけ・Contents の Read and write に絞ります。Research-Library にも届く鍵は登録できません

## 非公開の作品と鍵

「金澤文法」のように非公開の作品は、**鍵**（GitHub の読み取り専用トークン）を1回登録すると、押すだけで取得できます。鍵を使わず、端末に保存した PDF を選んで取り込むこともできます。

- 読む鍵は Research-Library だけ・Contents の読み取りだけに絞って作ります（アプリのリンクから開くと、名前・期限・権限は入力済み）
- 鍵は端末の中だけに保存し、GitHub（api.github.com）以外へ送りません。最初の画面の「鍵」から入れ替え・削除ができます
- 端末をなくしたときは、GitHub の Settings → Developer settings → Fine-grained tokens で取り消します
- 鍵は Papers の Pages に置いたプログラムから読めます。**Papers に書き込める人を増やさないでください**

## 開発者向け（ChatGPT・Claude を含む）

- 作品一覧は Windows 版と共通の `../config/contents.json`。作品の追加だけなら、ここを変えれば GrowUp🌱 で届く（Android 版の版上げは不要）
- プログラムを変えたとき: `release.json` の版と変更点を書く → `npm ci` → `npm run build` → `npm test`（要 playwright）→ `site/` ごとコミット。`site/` は生成物なので直接編集しない
- 同じソースから、Android アプリ KuriLine（`../../KuriLine`）の左タブ用も作る（`EMBED=1`。`static/embed.css` と `main.js` の `EMBED` の部分だけが違う）。単独版の動作は変えない。ここを直したら、KuriLine の試験も通す
- `site/` を GitHub Pages の `/Papers/KuriTexWork/` に置く。`site/` 以外（論文など）を Pages に載せない
- 鍵を扱うのは `src/main.js` の `pullPrivate`・`askKey` と、コメントの `src/notes-store.js` だけ。外部のスクリプトを足さない。`static/index.html` の Content-Security-Policy の通信先を増やさない
- コメントの画面とデータ形式は `../src/common/` にあり、PC 版と共通。変えたら両方の版を上げ、`../tests/e2e/notes.mjs` で往復を確かめる
- 非公開リポジトリの PDF や原文を `site/` に入れない
- `src/shared.js` の保存名と `site/sw.js` の場所を変えない（既存の端末が更新できなくなる）
