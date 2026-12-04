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

## 記録（commit ごと）

| SHA | 内容 |
|---|---|
| 7fdad5e | 進捗ファイル、データ監査の定義を事前固定 |
| c9c01c3 | UD-English-CHILDES の監査（重複除去、手作業判定） |
| e8dfd55 | 実験の条件と指標を事前固定 |
| 26673a1 | DSL の全列挙 MDL 実験と結果 |
| 405a028 | 条件 (b) の監査（定形 Aux、v7）、付加疑問の監査、03、05（定理 M）、06（定理 D・命題 S） |
| d87abe4 / ab90670 | 08 の結果、07、01、02 |
| a33f5aa | 04、09、10、11、12、失敗ルート、code/README |
| （この commit） | 00 の更新、統合版 PROJECT2_POS_EMERGENCE_FULL.md |

## 結果の要約

- 主結果：定理 D（位置指定の二分法）。前置副詞節つき疑問 (a) と補文述語の疑問 (b) があれば、支配を原始とする規則言語では H が唯一の最短規則（差 1 トークン）、線形のみの言語では「副詞節は飛ばすが主語内は線形」の混合規則が唯一の最短規則（複雑主語のすべてで誤る）。
- O1：定理 M。表面述語で切り替えられる仮説クラスでは MDL の差は O(1)。差の増加は E1 の形では不可能。
- 実測（大人 549,010 発話）：決定的な極性疑問 2、(a) 約 170、(b) 約 4,000、決定的な付加疑問 18。
- 判定：条件付き GO（E1 から E3 へ方向転換）。採点 54 / 68 / 60。
- 次の命題：`12_NEXT_PROMPT.md` の D★。

## 保存

push は拒否されたため、ローカル commit、`project2-pos-emergence.bundle`（`main` = 04b687c を前提とする main..branch）、`project2-pos-emergence.zip`、claude.ai Project への統合版の保存で保管する。
