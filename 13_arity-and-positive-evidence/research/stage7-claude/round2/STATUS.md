# Stage 7 (Claude) Round 2 — 状態

日付：2026-12-15（JST）
ブランチ：`13/stage7-claude-proof-simplification`（前回先端 `edd42fbc` から追記。競合なし）

## 基準

- 最新 main：`fa4a07d67580b6ef7315949fc92206188ac8256b`（研究開始時に `ls-remote` で確認。前回から変化なし、TeXは PR #761 と同一）。
- 前回成果（`research/stage7-claude/` 直下）は変更していない。

## 読んだ資料

- 原稿：`growth.tex`（`th:test` 全体）、`completion.tex` 全体、`learning.tex` 全体、`comparison.tex`（`th:boolean` まで）、`shape.tex`（付録B全体）、英日の対応箇所。`formalization/COVERAGE.md` の該当行。
- Research-Library（HEAD `95d76690`）：Straubing 1985、Seki ら 1991、VWJ 1987、Ginsburg–Spanier 1964、Yoshinaka 2015 を本文照合。Incitti 2001、Tilson 1987、Almeida ら 2009 は取得のみ（未読）。

## 進行と結果

| 課題 | 結果 | 区分 |
|---|---|---|
| 第一課題 `th:test` | 監査で誤りなし。各要素の必要性を確認（文字の必要性は有限検査つき）。置換しない | 証明済み（必要性の論証）＋有限検査 |
| 第二課題 第4節 | 監査で誤りなし。二段階正規化・後順reset・記録の必要性を確認。置換しない | 証明済み（構造分析） |
| 第三課題 第7節 | Y15 と照合。引用による置換は橋渡しが同程度で不採用 | 原典照合済み |
| 付録B `th:sh-lgchar` | **B1：Straubing で (iv)⇒(i) を置換。採用推奨** | 証明済み・英日TeX |
| 第8節 `th:boolean` | B2：Seki らの閉包性で置換。保留 | 条件付き・英日TeX |

## 実際の検証

- 一時コピーで英語 `latexmk -pdf`、日本語 `latexmk -xelatex`：B1単独、B2単独、Few sites＋B1＋B2 同時のすべてで成功（39頁・37頁、未定義参照なし）。
- `checks/replay.py` の `alignment()`：B1単独（ラベル96、文献23）、B2単独（97、22）、Few sites単独（96、23）、三つ同時（95、22）で通過。
- 有限検査 `checks/plain_cuts.py`（出力 `plain_cuts.txt`）。
- Lean：未実行。

## 保存

コミットは各段階でpush済み。成果物：`AUDIT.ja.md`、`PROOFS.ja.md`、`LITERATURE.ja.md`、`COUNTEREXAMPLES.ja.md`、`PROOF-COMPARISON.ja.md`、`HANDOFF.ja.md`、`CANDIDATE-{shape,comparison,references}{,.ja}.tex` と差分、`checks/`。
