# 00_PROGRESS — Project #2 RESET, Round 1: The Mathematical Laws of Possible Human Grammars

開始: 2026-12-04 (JST) / Claude Opus 5.5 セッション

## 目的
自然言語に可能な文法と不可能・稀な文法を分ける原理について、本質的に新しい数学的説明を与えられるかを探索する。候補 A〜E（＋任意の F）を競争させ、GO / CONDITIONAL GO / NO-GO を判定する。成功を演出しない。

## 基点
- repository: growupkuriyama-hub/Papers
- main HEAD (2026-12-04 `git ls-remote` で確認): `04b687c40cabd6afaed7520426af65a8aa0ff37d`（報告値と一致）
- 研究ブランチ `project2/possible-human-grammars-research`: リモートに**存在しなかった**ので main から新規作成（ローカル）
- 凍結 POS ブランチ `project2/poverty-of-stimulus-research`: `37a91226492c24a9cea0584a300b43d92b73c6f6`（報告値と一致、読み取り専用参照のみ・履歴は混ぜない）
- `project2/hierarchical-observation-research`: `3c2dc272c0a18d31b7d12ebde912096c00224cc6`（読み取り専用）

## 権限
- 読み取り: 可（公開リポジトリの clone）
- **push: 不可**。このセッションでリポジトリへの書き込み権限の付与が拒否された（auto-mode classifier による拒否）。迂回しない。
- → ローカル commit に切り替え。最後に git bundle（基点 main 04b687c4 を明示、`git bundle verify` 済み）、ZIP、統合 Markdown を生成し、チャットに添付して回収可能にする。

## 予定
1. 01 研究資産棚卸し
2. 02 一次文献・新規性監査（Steedman 2020, U20/Cinque, 分離可能順列, MCFG/LCFRS, 格と語順, subregular, iterated learning）
3. 08 実験プロトコルを先に保存 → code/ で n≤7 全順列の幅計算等
4. 03–07 各候補の探索
5. 10 採点 → 11 旗艦定理 → 12 敵対的監査 → 13 判定 → 14 次ラウンド依頼書
6. 統合版・bundle・ZIP

## 状態
- [x] 00 開始記録
- [ ] 01 … 14

## 次に実行すべき操作（中断時）
上の「状態」で未チェックの最初の項目から再開。bundle がある場合: `git clone <bundle> -b project2/possible-human-grammars-research`。
