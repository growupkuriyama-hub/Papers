# 00 PROGRESS — Round 4：人間的な構造的汎化に必要な情報と帰納バイアス

## 開始時の状態（2026-12-04 18:32 JST）

| 項目 | 値 |
|---|---|
| 基点 main | `04b687c40cabd6afaed7520426af65a8aa0ff37d`（`git ls-remote` で origin/main と一致を確認） |
| 研究ブランチ HEAD（開始時） | `19a28ff9960cca71ffea20ad0b31fd3b509d14b3`（Round 3 末尾） |
| 履歴の確認 | `git merge-base --is-ancestor` で 7227e92（Round 1）、8a30f8e（Round 2）、19a28ff（Round 3）がすべて HEAD の祖先。このコンテナのローカルブランチをそのまま継承（bundle からの取り込みは不要） |
| push 権限 | **今回は許可された**（`add_repo(push)` を 1 回）。浅い clone `/home/claude/papers` にローカル履歴を fetch し、`project2/poverty-of-stimulus-research` を origin に push。`git ls-remote` で `19a28ff…` を確認。Round 1–3 の履歴がはじめてリモートに載った |
| 保存先 | `research/project2-poverty-of-stimulus/round4-necessary-bias/` |
| 変更しないもの | main、既存論文、他ブランチ、過去ラウンドのファイル。PR・マージ・投稿はしない |

## データ

| 資源 | 状態 |
|---|---|
| UD_English-CHILDES gold（dev `9735fe4`）、UD-CHILDES silver（`c313f5f`） | 前回取得済み、このコンテナに残っている。CC BY-SA 4.0。再配布はしない（コードと集計値のみ） |
| **新たに判明した問題** | silver の 11 ファイルは子ども別ではなく**コーパス別の重複を含む**（例：Adam_Brown・Brown_Eve・Sarah_Brown はいずれも Brown コーパス全体、子の月齢 18.0–62.4 か月）。メタデータに子の識別子はない。Round 3 の「11 児」「Naima の例」は誤り。コーパスは 6 つ（Brown, Kuczaj, Weist, Braunwald, Providence, Thomas）。`speaker_age` は話者本人の年齢で、Target_Child の発話では子の月齢 |

## 仮説（開始時、未証明）

H0：助動詞前置と一致は、**宣言文の主語枠と疑問文の主語枠に同じ充填クラスと同じ素性を割り当てる**という一つの一様性バイアスで扱える。前置では宣言文が非診断的な証拠、一致では疑問文が非診断的な証拠になり、向きが逆になる。

## 最初の実験条件

依頼書 §8 の C0–C7 を、構文木を与えない文字列（O0）の枠モデル族で定義する（`10_EXPERIMENTS.md` に事前固定）。

## 記録（commit ごと、完全 SHA）

| SHA | 内容 |
|---|---|
| a9b1bb70294d1cd45c71b8007048fc009365e594 | 開始。push 許可、コーパスのファイル帰属の問題 |
| 9c802ede02965fd8ce14033f64873985fb46c982 | コーパス定義の事前固定（実行前） |
| a9739653e432ef2f73ad83088b4f90ee0c644e97 | コーパス実行（v1 ＋ 探索的 v2）、手作業判定、精度補正 |
| 718d8719acaaedfc25b45655c611e24d5ca6ff56 | 実験仕様の事前固定とコード（実行前） |
| a2896efcd3b4d2f173dc9ed85d7e96d36a00637a | 実験結果（同点の報告の修正、探索的な閾値 v2）、定理 R の実データ計算 |
| ee219ac49220f7d9146fbed6e56559133c30eae4 | 訂正、障壁と反モデル、B1（定理 U, A）、B2（境界）、B3（定理 R） |
| b8d1fad2aef25886c501be1cc6e13dbaec58c0bd | 文献、観測レベル、情報会計、コーパス監査、実験結果、監査、予測、判定、次の命題 |
| （この commit） | 00 の更新、統合版 PROJECT2_POS_ROUND4_FULL.md |

各段階で origin に push し、`git ls-remote` で一致を確認した。

## 結果の要約

- **定理 U（一様性による一致の移送）**：一致の読み出しを枠間で共有する学習者では、主語が不一致の疑問文・存在文が平叙文の主要部一致を決める（差 ≥ Σ t ln(n/t)）。共有しない学習者は平叙文の直接証拠がない限り決まらない。
- **定理 A**：助動詞を含む複雑主語が他の複雑主語と同じ値なら、H の疑問文が生成される。L の除外は充填部クラスの仮定 X に依存。
- **定理 R（希少性の閾値）**：不在が回避の証拠になるのは、分割の情報利得 Γ = Σ n_i KL(p̂_i‖p̂) が分割の費用を超えるときだけ。英語の子ども向け発話では Γ ≈ 1.2 ナット [0.3, 2.7] < 費用 4.8 ナット。期待件数 λ ≈ 3.6 に対して観測 1。
- **境界（B2）**：枠の一様性 B_U、クラス水準の合併と MDL B_M、読み出しライブラリ B_R、充填部クラスの同定 B_X のどれを外しても、同じ訓練に整合する反モデルがある（PFM 族の中で）。
- **実測**：大人の発話 549,010（6 コーパス）。決定的な極性疑問 1（全数判定）。一致の直接証拠は 1 万発話あたり 1.40、疑問文・存在文の非診断証拠は 2.06。英語の一致は頭 vs 最近接の水準では強い POS の事例ではない。
- **判定**：条件付き GO。採点 60 / 73 / 65（前回 54 / 68 / 60）。
- **次の命題**：X★（主語の境界の分布的同定と、一様性による移送の結合）。

## 最終確認

- 全コード（corpus_r4, sample_extra, corrected_rates, theoremR_corpus, pfm_experiment）を再実行し、保存した出力とバイト単位で一致することを確認した。
- 保存：origin のブランチ `project2/poverty-of-stimulus-research`、`project2-pos-round4.bundle`（前提 main `04b687c40cabd6afaed7520426af65a8aa0ff37d`、main..branch の Round 1–4 全履歴）、`project2-pos-round4.zip`、claude.ai Project `claude/project2-pos/PROJECT2_POS_ROUND4_FULL.md`。
