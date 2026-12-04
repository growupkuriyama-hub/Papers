# 00 PROGRESS — Round 2：構文横断的な知識移送（cross-construction transfer）

## 状態（2026-12-04 16:40 JST 開始）

| 項目 | 値 |
|---|---|
| 基点 | `main` = `04b687c`（リモートで確認、変化なし） |
| 前回の到達点 | ローカルブランチ `project2/poverty-of-stimulus-research` の HEAD `7227e92`（このコンテナに前回の作業ツリーがそのまま残っていた） |
| bundle | `/home/claude/out/project2-pos-research.bundle`：`git bundle verify` 成功（必要な ref は `04b687c`）、`list-heads` = `7227e92 refs/heads/project2/poverty-of-stimulus-research` |
| リモートの同名ブランチ | 無し（`git ls-remote` で確認） |
| push 権限 | **今回も拒否**（`add_repo(push)` が権限分類器で拒否）。再試行しない。ローカル commit、bundle・ZIP、Project 保存に切り替え |
| 保存先 | `research/project2-poverty-of-stimulus/round2-transfer/`（前回のファイルは保持） |

## 方針（著者の決定を反映）

- 前回の H/L/C＋Beta モデルは旗艦にしない。障壁（命題 N、定理 C、命題 R、定理 E）は基準結果として残すが、正しさ・新規性は未監査として扱う。
- 今回の中心：構文（位置）をまたぐ分布的証拠の合成で、目標構文（極性疑問文）の構造的一般化が決まるか。
- CHILDES・人間実験は行わない。合成データと計算検証のみ。

## 到達点（随時更新）

- [ ] 主モデル（文脈の形による閉包、`02_MODELS.md`）
- [ ] 反例・不可能性（`03_IMPOSSIBILITY.md`）
- [ ] T1 定理（`04_TRANSFER_THEOREMS.md`）
- [ ] T2/T3（`05_SAMPLE_COMPLEXITY.md`）
- [ ] 実験（`06_EXPERIMENTS.md`, `code/`）
- [ ] 橋渡し・監査・判定（07–09）

## commit 記録（ローカルのみ、リモート未 push）

| 内容 | SHA |
|---|---|
| （開始時）前回 HEAD | 7227e92 |
