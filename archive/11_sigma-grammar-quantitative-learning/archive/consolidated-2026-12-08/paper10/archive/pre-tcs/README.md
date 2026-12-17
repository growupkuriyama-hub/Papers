# 論文10：TCS向け改稿前の保存版

[旧稿のTeX](pre-tcs.tex) · [旧稿のPDF（29ページ）](pre-tcs.pdf) · [現行の英語版](../../main.pdf) · [現行の日本語版](../../japanese/main_JP.pdf)

このフォルダのTeXとPDFは、[改稿前コミット `a27f131`](https://github.com/growupkuriyama-hub/Papers/commit/a27f131e747551950c072acec3114e67835b9824) にあったファイルをそのまま複製したものです。[PR #190](https://github.com/growupkuriyama-hub/Papers/pull/190) で本文から削除・統合した内容も含め、**旧稿全体**を保存しています。現行稿とは別の研究記録です。旧稿から部分的に戻すときは、改稿時に直した仮定・証明・計数も比較してください。

## 本文から外した内容の索引

| 旧稿の内容 | 保存先と扱い |
| --- | --- |
| 単項記号付きの指数下界、置換補題、同一シグネチャでの分離 | [旧稿 L1059–1180](pre-tcs.tex#L1059-L1180)。現行稿では一般下界を中心にしたため独立の構成を省略。 |
| 単項記号なしのマーカー構文、直接代替が失敗する例、置換の詳細 | [旧稿 L1181–1319](pre-tcs.tex#L1181-L1319)。現行稿には短い AND/XOR 比較を残し、元の構文と証明の詳細はここに保存。 |
| 8種の非アフィンブール演算ごとの構成と、任意シグネチャでの従来の2元証明 | [旧稿 L1320–1481](pre-tcs.tex#L1320-L1481)、[旧稿 L1482–1607](pre-tcs.tex#L1482-L1607)。現行稿では一般の連言文脈の下界に整理。2元分類を戻す場合も、2値が実現するという現行稿の条件は落とさない。 |
| 可換冪等観測器の探索と有限範囲の結果、旧版の未解決問題 | [旧稿 L1977–2003](pre-tcs.tex#L1977-L2003)、[旧稿 L2068–2112](pre-tcs.tex#L2068-L2112)。準群との一般的な同値や任意の `Σ` 文法への拡張は未解決で、定理として復元しない。 |
| 計算チェックの付録（i–xx） | [旧稿 L2113以降](pre-tcs.tex#L2113)。実験コード・結果は既存の [研究ディレクトリ](../../research/) と [改稿前のスナップショット](https://github.com/growupkuriyama-hub/Papers/tree/a27f131e747551950c072acec3114e67835b9824/10_tree-grammar-observer-complexity/research) に保存。 |

索引は主な削除・統合箇所の案内です。細かな削除・変更も含む全差分は [PR #190 の差分](https://github.com/growupkuriyama-hub/Papers/pull/190/files) か下のコマンドで確認できます。

## 復元手順

1. **読むだけなら**、このフォルダのPDFを開いてください。TeXもそのままコピーできます。
2. **一部だけ戻すなら**、現行の `main` から新規ブランチを作り、該当箇所だけを編集で取り込みます。新旧の定理ラベル・仮定・証明を照合し、必要なら日本語版も同期します。PR #190 を丸ごと取り消す必要はありません。
3. **旧版を当時の関連ファイル込みで開くなら**、リポジトリのルートで別の作業ツリーを作れます。現行ブランチと作業中のファイルは変わりません。

```sh
git worktree add --detach ../paper10-pre-tcs a27f131e747551950c072acec3114e67835b9824
```

英語稿の改稿差分を固定された版同士で見るには、リポジトリのルートで次を実行します。

```sh
git diff a27f131e747551950c072acec3114e67835b9824 26aeaed0a5168921a6e2b3f848a72d831208bee7 -- 10_tree-grammar-observer-complexity/main.tex
```

元ファイル：[TeX](https://github.com/growupkuriyama-hub/Papers/blob/a27f131e747551950c072acec3114e67835b9824/10_tree-grammar-observer-complexity/main.tex) · [PDF](https://github.com/growupkuriyama-hub/Papers/blob/a27f131e747551950c072acec3114e67835b9824/10_tree-grammar-observer-complexity/main.pdf) · [進捗記録](https://github.com/growupkuriyama-hub/Papers/blob/a27f131e747551950c072acec3114e67835b9824/10_tree-grammar-observer-complexity/PROGRESS.md)。
