# 00_PROGRESS — Project #2 Round 2 "One Rule Apart"

開始: 2026-12-04 22:40 JST / Claude Opus 5.5

## 履歴の復元
- 依頼書が入力とする `project2_round1_all.zip` は**今回のアップロードに含まれていなかった**（/mnt/user-data/uploads には依頼書 Markdown のみ）。取得を装わない。
- 代わりに、同じ作業環境に残っていた Round 1 の bundle `/home/claude/outputs/project2_round1.bundle`（sha256 bef660cf0a0d0ff50d3bf86e3b89d4dfba1b01c2fd2887567dfc8f82dac5b788）を使用。これは Round 1 で著者に添付し ZIP に同梱したものと同一ファイル。
  - `git bundle verify`: okay。前提 ref `04b687c40cabd6afaed7520426af65a8aa0ff37d`。
  - `git bundle list-heads`: `16013e22a37ce2c1beec58db46481cd04d2ad936 refs/heads/project2/possible-human-grammars-research`。
- `git ls-remote`（開始時）: main = 04b687c4…（変化なし）、研究ブランチはリモートに**存在しなかった**。
- main の shallow clone（HEAD 04b687c4）に bundle から fetch し、16013e22 が祖先であることを確認。

## 権限
- 今回は正規の手段（リポジトリ追加・push 権限要求）で書き込み権限が**付与された**（Round 1 では拒否）。
- `git push -u origin project2/possible-human-grammars-research` 成功。`git ls-remote` で 16013e22… がリモートにあることを確認（Round 1 の内容が初めてリモートに載った）。force push なし。

## 作業先
`research/project2-possible-human-grammars/round2-one-rule-apart/`（Round 1 のファイルは変更しない）

## 予定（依頼書 §10 の順）
1. Round 1 監査（Cor. A.2 の完成、包含の最小 n）・Φ_grade の反証・A1 の独立計算と証明
2. 処理器 M0–M3 の定義と全列挙（Sep 外も含む）
3. N1 の範疇モデルを定義・commit → m 小で探索 → 証明/反例
4. Dryer 五言語の原典監査、独立領域の PREREG と検証
5. A2、統合、敵対的監査、採点、判定

## commit / push 記録（全て push 成功、各回 `git ls-remote` で一致を確認）
- 7cd44f16 開始記録
- 3121d890 Round 1 監査・A1 定理と 3 実装
- d3d44589 処理器 M0–M2e、Φ_grade 反証、2×2 表
- d48beac1 N1 モデル定義（探索前）
- 26d57619 N1a/b/c 証明、有限語彙の非 CFL
- 707a1522 Dryer 五言語監査
- 33125bc7 PREREG（データ取得前）
- 4e8cf169 A2・文献・経験的結果
- b914cf52 プロトコル・結果（全再実行で出力一致）・統合・監査
- 以降: 判定・凍結文書・統合版（最終 SHA は最終返答と 13 に記載）

## 結論
- **NO-GO（凍結）**。採点 44 / 68 / 35（Round 1: 43 / 74 / 60）。
- 一番価値がある結果: Theorem C（06）。
- 依頼書の最終問いへの答え: 既存理論間の数学的対応を明らかにした段階（11）。

## 未完
- 一般の選択木（同種の複数項・型上昇・素性）、Steedman の忠実モデル。
- 2413 の 4 言語の一次資料（取得不能）。Shupamem（Nchare 2012）。
- 予想 B.1（c ≤ p_{M2a}）の証明。地域（macroarea）感度分析。
- 再開条件は 14_NEXT_PROMPT.md。
