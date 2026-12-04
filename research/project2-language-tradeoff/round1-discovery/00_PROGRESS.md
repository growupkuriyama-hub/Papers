# 00_PROGRESS — Project #2 独立探索 Round 1: The Mathematical Laws of Trade-offs in Human Language

開始: 2026-12-05 01:40 JST / Claude Opus 5.5

## 基点
- `git ls-remote`（開始時に実測）: origin/main = `04b687c40cabd6afaed7520426af65a8aa0ff37d`（過去の記録と同じだったが、実測で確認）。
- 新規ブランチ `project2/language-tradeoff-research`: リモートに存在しなかったため origin/main から作成。
- 参照のみ（変更しない）: `project2/possible-human-grammars-research` @ 97c2c3c48caedcff1199a08d4fd148efa7c96772（リモートに存在を確認）、`project2/poverty-of-stimulus-research` @ 37a91226…。
- 旧候補 C の資料: 上記ブランチの `round1-discovery/05_C_INFORMATION_TRADEOFF.md`, `10_CANDIDATE_COMPARISON.md`（ローカル clone から読み取り）。

## 権限
- このセッションで正規の手段により付与された push 権限を使用（同セッション内の前回作業で付与済み）。最初の push の成否を下に記録。

## 予定（依頼書 §7）
Phase 0 監査 → Phase 1 文献・現象固定・A–E 比較 → Phase 2 旗艦 ≤ 2 → Phase 3 敵対的検証 → Phase 4 事前固定の実証 → Phase 5 判定・保存

## commit / push 記録（全て push 成功、各回 `git ls-remote` で一致を確認; 新しい順）
- c8eadd6 significance/novelty, final decision (NO-GO 20/40/10), freeze conditions, code README
- c143ce4 prereg test results (inconclusive), flagship summary (none), adversarial review
- 509eaed PREREG (Part I of 12) fixed before extracting subject/object order data
- db3daaf formal model; routes A-E with theorems/reductions (A1 MSO no-gap, A2 SL failure, A3 log-vs-linear, B1 dichotomy, C matching, D online cue, E DOM price)
- f35fe49 baseline audit (old C recheck), primary literature, phenomena scope
- 47128e7 start record
- 以降: 再実行の確認・統合版（最終 SHA は最終報告に記載）

## 結論
- **NO-GO（凍結）**。採点 20 / 40 / 10（旧候補 C: 11 / 45 / 15）。
- 最重要の結果: Thm A1（MSO 定義可能な混同関係では、有限状態の局所標示が大域的最適の在庫数を達成する）と Thm A2・A3（それより強い局所性での初等的な分離）。
- 事前固定の実証（12）: 決着せず。予期しない観察は探索的。

## 未完
- 二方向（MSO 文字列変換）での Ω(d) 下界（予想）。
- Aissen 2003、Malchukov 2008、Berdicevskis & Piperski 2020 本文など未読資料（02, 13）。
- 12 の探索的観察の新データでの事前固定検定。

## 再現性（最終再実行 2026-12-05 JST, Python 3.13.18）
全 4 スクリプトを再実行。`code/out/*.json` 3 ファイルの SHA-256 が再実行前と完全一致（`code/out/SHA256SUMS.txt`）。stdout のみのスクリプト（t0, e1）は数値一致を目視確認。
