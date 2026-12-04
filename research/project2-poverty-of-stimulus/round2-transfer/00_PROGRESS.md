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

- [x] 主モデル（文脈の形による閉包、`02_MODELS.md`）
- [x] 反例・不可能性（`03_IMPOSSIBILITY.md`）：命題 T2a（共有の検証不能性）、W（局所窓の近道の排除）、L（規則形式は学習されない）、P・C（負の転移）
- [x] T1 定理（`04_TRANSFER_THEOREMS.md`）：定理 A（文頭 1 文脈＋文末 1 文脈で NP がちょうど決まり、片方の端だけでは決まらない）
- [x] T2/T3（`05_SAMPLE_COMPLEXITY.md`）：識別不能 対 定数（MQ）、率の比（正例のみ）、指数分離は失敗ルート
- [x] 実験（`06_EXPERIMENTS.md`, `code/`）
- [x] 橋渡し・監査・判定（07–09）：判定は条件付き GO、採点 52 / 63 / 56

## 次の最小命題

`09_FINAL_DECISION.md` §6 の P★★（端の定理）。第一手は 𝔉 に that 関係節・前置詞句・主要部後置の鏡像を加えた三変種での Exp1・Exp3 の再実行。

## commit 記録（ローカルのみ、リモート未 push）

| 内容 | SHA |
|---|---|
| （開始時）前回 HEAD | 7227e92 |
| 進捗ファイル、文法 F、Exp1–3 | cb5ef94 |
| 定理 A、不可能性、T2/T3、実験・文献・橋渡し | 0998da8 |
| 監査・判定・統合版 | 会話の報告に記載 |
