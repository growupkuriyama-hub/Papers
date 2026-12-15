# Stage 7 (Claude) — 状態

日付：2026-12-15（JST）
ブランチ：`13/stage7-claude-proof-simplification`（最新mainから新規作成。同名ブランチは存在しなかった）

## 正本

- 研究開始時の最新main：`fa4a07d67580b6ef7315949fc92206188ac8256b`（PDF更新のみのコミット）。
- `34fa6c53441eac54cc0b6d7a154a4287ea9459fb`（PR #761）との差分は `main.pdf` と `japanese/main_JP.pdf` だけで、TeXは同一。したがって本研究の正本は PR #761 のTeXであり、PDFもそれに追随済み。

## 読んだもの

- 原稿：`main.tex`、`classification.tex`（証明部品表を含む）、`growth.tex`、`completion.tex`、`period.tex`、`obstruction.tex`、`learning.tex`、`degree.tex`、`shape.tex`（前半）。`comparison.tex`、`shape.tex` 後半、`japanese/` は参照箇所の確認のみ。
- 研究記録：`STAGE6-INTEGRATION.ja.md`、`stage6-gpt/ROUND3-HANDOFF.ja.md`、`ROUND3-PROOF-COMPARISON.ja.md`、`ROUND3-RESEARCH.ja.md`、`ROUND3-COUNTEREXAMPLES.ja.md`、`stage6-claude-independent/RESULTS.ja.md`。
- 研究パック `Paper13_Stage6_Claude_Astra_Research_Pack.zip`（作業中に追加提供）：`SOURCE_MAP.ja.md`、`PDF_MANIFEST.tsv`。原典は 14-05 Ogden–Ross–Winklmann（合本 pp.85–90、原著 pp.410–413）、17-01 Mengel–Vinall-Smeeth（合本 pp.2–20、§3）、07 Pin（Prop. 3.17, Thm. 1.9, Prop. 4.37 の該当箇所）を本文で照合した。その他は目次のみ。
- 未読：`research/LEDGER.md`、Stage 5記録、`stage6-preparation/`、GPT第1・2回の全文、private `Research-Library` 本体（本セッションでは研究パック経由の原典のみ）。

## 完了した作業

1. 第5節（period.tex）と付録C.1（degree.tex）の主要補題を独立に監査した。誤りは見つからなかった（`PROOFS.ja.md` §4）。
2. 証明部品の依存関係と負担を分析した（`BOTTLENECKS.ja.md`）。
3. 採用候補 P1：Returns（M7）・Exchange（M8）・「A common bound for short changes」段落を一つの補題 **Few sites** に統合する完全な証明を作り、英語TeXの差替え版を作成した（`CANDIDATE-period.tex`、差分 `CANDIDATE-period.diff`、呼出し側 `CANDIDATE-callers.diff`）。
4. 差替え版を一時ディレクトリに適用し、英語版を `latexmk -pdf`（39頁）、日本語版を `latexmk -xelatex`（37頁）でコンパイルした。どちらもエラー・未定義参照なし、頁数は現行と同じ。日本語版の差替えは `CANDIDATE-period.ja.tex`・`*.ja.diff`。
5. 補助命題 P2（場所間の可換性は像の大きさ条件なしで成立）と P3（対角でのK到達）を証明した。P3は現行の次数を改善しないので本文採用を推奨しない。
6. 既存定理による置換の可否を原典で照合した（`LITERATURE.ja.md`）。不成立の方向は `COUNTEREXAMPLES.ja.md`。

## 検証状況

- 新しい証明はすべて手書きの全称証明。Lean・第三者監査は未実施（Lean環境なし）。
- TeX：英日の差替え版をコンパイル確認（一時コピー上）。mainの原稿には手を入れていない。
- 有限計算は行っていない。

## 次の課題

`HANDOFF.ja.md` を参照。
