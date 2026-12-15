# Stage 7 (Claude) — 引継ぎ

## 到達点

- **採用推奨（証明済み・英日TeX完成・両版コンパイル確認）**：P1 Few sites。Return（M7）・Exchange（M8）・「A common bound」段落を一つの補題 `lem:fewsites` に置き換える。量的結論は不変。
  - 英語：`CANDIDATE-period.tex`（period.tex 全体の差替え）、`CANDIDATE-period.diff`、`CANDIDATE-callers.diff`（degree.tex・classification.tex）。
  - 日本語：`CANDIDATE-period.ja.tex`、`CANDIDATE-period.ja.diff`、`CANDIDATE-callers.ja.diff`。
  - 一時コピーで適用し、英語 `latexmk -pdf`（39頁）、日本語 `latexmk -xelatex`（37頁）がエラー・未定義参照なしで完了。main 原稿には未適用。
- **監査**：period.tex・degree.tex の主要補題に誤りなし（`PROOFS.ja.md` §4）。
- **保存のみ**：P2（場所間の可換性は像条件なしで成立）、P3（対角のK到達；次数9になるので不採用）。
- **不成立の記録**：F1–F7（`COUNTEREXAMPLES.ja.md`）。

## 採用時の確認事項

1. Lean：Return・Exchange に対応する既存チェックポイントがあれば、Few sites への対応付けが必要。新証明の論証は旧三か所の文の並べ替え（`PROOFS.ja.md` §1.4）なので、既存の形式化部品を再利用できる可能性が高いが未確認。
2. 部品表の番号：M7–M9 の中身が入れ替わる（M7 Distinct powers、M8 Sites、M9 Few sites）。他節・付録・`formalization/COVERAGE.md` が部品番号を参照していないか確認する。
3. 「M7 は文法も代入可能性も使わない」「M8 は文法を M6 経由でしか使わない」という説明が消える。モジュール性の宣伝を重視するなら不採用の理由になりうる。

## 本質的な残課題（変化なし）

1. 低ランク段で、共通語 `z` を持つ同一ラベルの置換箇所（Sites）を使わずに短い相対帰還を得る文法上の原理。型だけでは不可能（Round 3 C7）。これが得られれば Sites の段ごとの再適用と Few sites の場所条件が消える。
2. 対角 C.1 の Step 3–5（可換性・バッチ・冪等化）を次数8を保ったまま短くする方法。P3 は一段目を短縮するが最終段で `N` を一つ失う。最終段で Sites を使わない方法（＝課題1の対角版）が必要。
3. 二穴の Uniform reduction（84行、本稿最長の証明）の再設計は本研究で着手していない。無平方語の存在により、冪の移動だけによる代替は不可（F6）。

## 本研究で読まなかったもの

`research/LEDGER.md`、Stage 5 記録、`stage6-preparation/`、GPT第1・2回の全文、private Research-Library の本体、研究パック中の 04・05・16・18・19 の本文（目次のみ）。
