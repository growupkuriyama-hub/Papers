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

## 記録

| SHA | 内容 |
|---|---|
| （この commit） | 開始 |
