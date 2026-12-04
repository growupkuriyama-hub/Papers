# 00 PROGRESS — Round 3：構造依存性は共同文法学習から創発するか

## 状態（2026-12-04 17:33 JST 開始）

| 項目 | 値 |
|---|---|
| 基点 | `main` = `04b687c`（`git ls-remote` で確認、変化なし） |
| 前回までの履歴 | このコンテナのローカルブランチ `project2/poverty-of-stimulus-research` に HEAD `8a30f8e`（Round 1 末尾 `7227e92` を含む）がそのまま残っていた。bundle `project2-pos-transfer.bundle` も `verify` 成功、`list-heads` = `8a30f8e`。取り込み作業は不要だった |
| リモートの同名ブランチ | 無し |
| push 権限 | **今回も拒否**（`add_repo(push)`、1 回だけ確認）。ローカル commit・bundle・ZIP・Project 保存に切り替え |
| 保存先 | `research/project2-poverty-of-stimulus/round3-emergence/` |

## データアクセスの確認

| 資源 | 結果 |
|---|---|
| childes.talkbank.org, git.talkbank.org, huggingface.co, osf.io | シェルからの接続は egress proxy が拒否（HTTP 403）。迂回しない |
| UD_English-CHILDES（GitHub, UniversalDependencies, dev ブランチ `9735fe4`） | 取得成功。gold UD 木、48,183 文、CC BY-SA 4.0 |
| UD-CHILDES silver（GitHub, xiulinyang, `c313f5f`） | 取得成功。silver UD 木、1,197,471 文、11 児、話者役割・文タイプ・月齢つき |

計測は研究者側の集計に限る（解析木を学習モデルの入力にしない）。

## 次の作業

1. `03_DATA_AUDIT.md`：大人の発話での倒置疑問文・複雑主語・前置副詞節・一致の診断環境の頻度。
2. O1（安価な上書き）の定式化と証明。
3. E1–E3 の探索。
