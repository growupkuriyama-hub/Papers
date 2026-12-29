# KuriTexWork Android 版（閲覧専用）

登録作品の PDF を Android の Chrome で読むためのアプリです。編集・組版・GitHub への書き込みはできません。Windows 版とは独立していて、互いの版や動作に影響しません。

## 使い方

- 作品名を押すと PDF を取得して開きます。一度開いた PDF は通信なしで読め、前に読んだ位置から始まります
- 2本指で拡大・縮小。ページ番号を押すと、指定したページへ移動します
- **ファイル更新✨**: 開いている PDF を GitHub の最新版に取り直します
- **GrowUp🌱（バージョン更新）**: アプリ本体と作品一覧を更新します。押したときだけ動き、全ファイルの SHA-256 が合わなければ今の版のままです。保存済みの PDF と読んだ位置には触れません

「金澤文法」のように公開されていない作品は、端末に保存した PDF を選んで取り込みます。トークンやパスワードは扱いません。取り込んだ PDF は端末の外へ送りません。

## 開発者向け（ChatGPT・Claude を含む）

- 作品一覧は Windows 版と共通の `../config/contents.json`。作品の追加だけなら、ここを変えれば GrowUp🌱 で届く（Android 版の版上げは不要）
- プログラムを変えたとき: `release.json` の版と変更点を書く → `npm ci` → `npm run build` → `npm test`（要 playwright）→ `site/` ごとコミット。`site/` は生成物なので直接編集しない
- `site/` を GitHub Pages の `/Papers/KuriTexWork/` に置く。`site/` 以外（論文など）を Pages に載せない
- 非公開リポジトリの PDF や原文を `site/` に入れない
- `src/shared.js` の保存名と `site/sw.js` の場所を変えない（既存の端末が更新できなくなる）
