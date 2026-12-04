# 00 PROGRESS — Round 5：分布的不変量からの統語構造の創発

## 開始時の状態（2026-12-04 20:12 JST）

| 項目 | 値 |
|---|---|
| 基点 main | `04b687c40cabd6afaed7520426af65a8aa0ff37d`（`git ls-remote` で origin/main と一致） |
| 研究ブランチ HEAD（開始時） | `a159dd774efaeb4754090e7eab29c4a325af94e4`（Round 4 末尾。origin と一致。`git merge-base --is-ancestor` で祖先を確認） |
| 作業ディレクトリ | ローカルの浅い clone `/home/claude/papers`（Round 4 で作成）。bundle からの復元は不要 |
| push 権限 | Round 4 で許可済みのセッション権限を引き続き使う。最初の commit の push で確認する |
| 保存先 | `research/project2-poverty-of-stimulus/round5-invariants/` |
| 変更しないもの | main、過去ラウンドのファイル、既存論文、他ブランチ。PR・マージ・投稿・force push はしない |
| 注意 | Round 3 で `__pycache__` の .pyc が commit されていた。今回は `PYTHONDONTWRITEBYTECODE=1` で実行し、過去ファイルを変更しない |

## 読んだ資料

依頼書 `claude_pos_round5.md`、Round 4 の `04`–`08`, `10`, `14` と `code/pfm_experiment.py`（PFM の BIC は観測済みセルだけを数える：`t1_cost` の `k += 2` はセルごと、`t2_cost` は値ごとに `len(GROUPS)-1`）。

## 最初の証明課題

1. Round 4 定理 U2 の反例（観測済みセル数の差）の数値確認と、修正定理。
2. 定理 R の閾値の言い方の訂正（λ > Δκ は十分条件で必要条件ではない）。
3. 補題 I0（既知の重みで主節 Agr の境界を回復）の帰納証明と、H/L の Parikh 同値の障壁。
4. 𝔄 の正例の差行列の厳密な零空間。重みを知らずに境界を学べるか。

## 記録

| SHA | 内容 |
|---|---|
| （この commit） | 開始 |
