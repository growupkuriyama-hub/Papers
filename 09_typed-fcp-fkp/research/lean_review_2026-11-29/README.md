# 論文09：Lean形式化・共通ライブラリ構築 第1回コメント

- 対象：Papers/09_typed-fcp-fkp/main.tex（24頁の2026-11-28版）
- Papers main commit: `fd3fe3ec18dfddd3478d13ea50b00caaee70fb07`
- TeX blob: `c6ef28a9a53a3459e14da2648ae860383e4936bf`
- [対象原稿](https://github.com/growupkuriyama-hub/Papers/blob/fd3fe3ec18dfddd3478d13ea50b00caaee70fb07/09_typed-fcp-fkp/main.tex)
- [開発 PR #186](https://github.com/growupkuriyama-hub/Papers/pull/186)
- 形式化ソース：`KuriyamaMathlib/`（`kuriyama-mathlib/bootstrap`）

このZIPは論文に関するコメント・検証境界・今後の数学的作業を分離したもの。原稿への直接変更は行っていない。第1回の新規コードはCIによる確認を要する。初回bootstrap CIの成功は、新規コードの検証成功を意味しない。

- `01_REVIEW_JA.md`：原稿への具体的なコメント
- `02_FORMALIZATION_MAP.tsv`：TeXラベルとLean宣言、未接続部分
- `03_NEXT_PROOF_TASKS.md`：次の形式化の依存順と受入基準
