# IJFCS 投稿準備：組版と投稿規程（2026-12-01）

## 1. 調べた規程

### World Scientific の AI 方針

- 公式ページ（`worldscientific.com/authors/position-statements/ai-tools`）と IJFCS の投稿規程ページ（`worldscientific.com/page/ijfcs/submission-guidelines`）は、この作業環境からは開けなかった（Astra の査読時も同じ）。
- 二次資料（Enago の World Scientific AI ガイドラインのまとめ、2026-04-01 更新）によれば：
  - 原稿の執筆（言語の手直しを含む）・図・データの収集と分析に AI を使った場合は、Materials and Methods か、謝辞・序論などそれに相当する節で開示する。
  - 原稿の文章の下書きへの使用も、人による確認と開示を条件に認められる。
  - 著者は原稿の独創性と完全性に責任を負う。
  - AI が作ったものを、機械によらない研究データ・結果であるかのように示すことは認められない。
  - AI が作った内容が適切かどうかの最終判断は、その雑誌の編集者にある。
- **公式の文面は未確認。** 投稿前に、著者が公式ページを開いて確かめること。

### IJFCS の組版

- 公式のスタイルガイドのページ（`worldscientific.com/page/ijfcs/stylefiles-readme-2e`）によれば、LaTeX2e のクラスと見本は `ijfcs-2e.zip` にまとまっている。中身は `ws-ijfcs.cls`、見本 `ws-ijfcs.tex`、BibTeX 用 `ws-ijfcs.bst` など。
- Astra が確認した組版ガイド（`ws-ijfcs.pdf`、2025-01-16）の要点：
  - Abstract は 200 語未満、引用と別行立ての数式なし
  - 本文 10pt、版面の幅 5 インチ
  - 文献は第一著者のアルファベット順の番号式
  - 付録は文献の後
  - 米国式綴り、running head は 8 語以下、ORCID 推奨

## 2. 今回したこと（クラスによらない部分）

| 項目 | 状態 |
|---|---|
| Abstract 200 語未満・引用なし・別行の数式なし | 済（197 語） |
| 文献をアルファベット順の番号式に | 済（natbib の `numbers,sort&compress,square`。`\citealp` は `\citep` に） |
| 米国式綴り | 済（前回） |
| running head | 済（`Context and Kernel Presentations`、4 語） |
| 付録の位置 | 付録なし（圧縮で削除） |
| 表の幅を版面 5 インチ（12.7 cm）以内に | 済（前回、約 12.3 cm） |
| AI の使用の申告 | 済（下の 3） |

残した定理・証明などの環境 68 個は前の版（4a93ec1）と同じ（引用命令の書き換えを除く）。

## 3. AI の申告（書き直した文面）

方針の要点（開示する、人が確認する、著者が責任を負う）だけを、事実に沿って短く書いた。証明の下書きに使ったことは、開示が求められている範囲なので省いていない。

> **Use of AI tools.** Generative AI tools (Anthropic's Claude and OpenAI's ChatGPT, among others) were used in drafting and revising proofs and text, in writing the scripts for the computational checks and the Lean 4 formalization, and in checking the arguments. The author reviewed and verified all content, including through the Lean formalization, and takes full responsibility for this article.

## 4. 残り（ws-ijfcs.cls が必要）

この作業環境からは World Scientific のサイトに接続できず、`ijfcs-2e.zip` を取得できなかった。著者が zip を添付すれば、次を行う：

1. `\documentclass{ws-ijfcs}` に切り替え、見本 `ws-ijfcs.tex` の形（`\markboth`、`\catchline`、`\title`・`\author`・`\address`、`history`、`\keywords`）に合わせる
2. クラスが定義する定理環境との重複を解消し、番号の付け方をクラスに合わせる
3. 文献を `ws-ijfcs.bst` の書式に合わせる（いまは手書きの `thebibliography`）
4. 表と長い数式の幅を版面で確認し、頁数を測る
5. ORCID を入れる（著者の実際の ORCID が必要）

## 5. ws-ijfcs への移行（2026-12-01 夜、著者が `ijfcs-2e.zip` を添付）

- `ws-ijfcs.cls`（v1.5g、2025-01-14）を論文のフォルダに置き、`\documentclass{ws-ijfcs}` に切り替えた。見本 `ws-ijfcs.tex` に合わせて `\markboth`・`\catchline`・`\title`・`\author`・`\address`（`\email`）・`history`・`\keywords` の形にした。
- 定理環境はクラスの定義を使い、`fact`・`openproblem`・主定理 `mainthm` だけを追加。番号は `\numberwithin{theorem}{section}` で節ごとのまま（Lean の対応表 `NUMBERING_2026-12-01.md` がそのまま使える）。クラスの既定は通し番号なので、編集部の指示があれば切り替える。
- `geometry`・`lmodern`・`amsthm` を外した。`enumitem` は `enumerate`（見本と同じ）に変更。
- 表 2 つをクラスの `\tbl{見出し}{表}` の形に（`\caption` のままだと表の直後の本文が重なって印刷された）。
- 文献を WSPC の書式（著者, 題, {\it 誌名} {\bf 巻}(号) (年) 頁.）に変換。順序はアルファベット順の番号式のまま。
- **クラスの不具合への対処**：クラスは草稿の日付行を出力ルーチンの中で段落として組むため、定理がちょうど頁の変わり目で始まると、その定理の見出しが頁上端の日付行に吸い出されていた（Lemma 4.2、Theorem 6.7 で発生）。前文で `\trimmarks` の中だけ `\everypar` を空にして解消。
- 結果：IJFCS の版面で 28 頁、未定義参照なし、はみ出し（Overfull）0。定理・証明などの環境 71 個（主定理を含む）は移行前と同じ（列挙の番号の書式を除く）。

残り：ORCID（著者の実際の番号が必要。任意）。

2026-12-03：ORCID（0009-0006-4612-0616）を英日の著者欄に入れた。
