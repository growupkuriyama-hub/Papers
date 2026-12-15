# Stage 7 統合・研究索引（2026-12-15）

基準 main: `fa4a07d67580b6ef7315949fc92206188ac8256b`（Stage 6統合後のPDF更新）。研究元: `13/stage7-claude-proof-simplification` の `f9fecdf93f52090f7339fda8b3ba20f653726877`。研究ディレクトリ34ファイルをGit treeごと保存（`3e324d1df560e4521c8dde1f1a2f1d3ae78772b3`）。旧版は[基準コミット](https://github.com/growupkuriyama-hub/Papers/tree/fa4a07d67580b6ef7315949fc92206188ac8256b/13_arity-and-positive-evidence)から取得できる。

## 採用

- P1 Few sites（第5節）：Returns、Exchange、短い変更に対する共通評価を一つの具体的補題へ統合。二箇所の実編集長から像上の置換を得ること、三つの接頭型の一致から相対帰還を得ること、二重数え上げで端点を固定すること、Crossingを適用することを照合した。英語版で因子Xの終点（次のzを含まない）を明記し、受理保存・短い文脈に関する同値性の表現を英日で明確にした。交換の数学的機構そのものは残る。局所周期と対角評価の量的結論は不変。
- B1（付録B）：局所群の特徴付けの(iv)⇒(i)をStraubing 1985 §4.1、定理4.3・10.2への帰着に置換。Reader07の原典（印刷頁65–68、91–93）で、(α,k)の定義、有限群のM-多様体と合同の対応、LH=H*LIを照合した。k≥1とし、長さ2k+1の因子を長さk+1の接頭語に写す準同型の核αを使う。長さ2k未満は語自体、長さ2k以上では先頭・末尾2k文字とα類で従来の値が決まるため、sの核は(α,2k)を含む。局所群の条件と(iii)からの具体的なk=|S|・極大部分群の選択を維持。旧滑り因子補題・境界積の記号は本文から削除するが研究履歴と既存Leanには保存。

## 保留・維持

- B2：第8節のブール判定のAFL閉包性による別証明は、逆準同型の有効構成の説明が未整備であるため今回は採用しない。現行の自足的な構成、GS64の文献を維持。
- P2/P3：場所間の可換性、対角でのK到達は研究資産として保存。次数9に悪化する経路は採用しない。
- 多穴の一様簡約・短い充足、学習保証は現行証明を維持。代替経路が見つからなかったことは最適性の証明ではない。

## 検証

英日全TeXを展開し、ラベル95件、文献キー23件、独立行数式67件の整合、重複ラベル・未解決の参照・引用キーなし、環境の対応を静的確認。基準の97ラベルから2件減（3補題削除、1補題追加）、文献数不変。既存有限検査のコードと数値出力は保持し、replay.txtの整合検査3行のみ更新。Claudeによる一時コピーの英日ビルドとalignment()の成功記録は下記研究資料にある。本統合セッションでの実コンパイル・全Python検査・Lean再実行は未実施。既存のLean対応表は423ea732の基準版を対象とする。新証明経路の形式化は未完了。独立した人間の査読は未実施。PDF自動生成ワークフローは維持する。

主定理・分類・学習保証・指数下界・次数8（証拠費用 O_s(|G|^5 T_G^3)）を変更しない。査読負担の推定116（TCS #1=100）は主観的な参考値で、実測値ではない。

## 研究索引

- 第1回：[STATUS](stage7-claude/STATUS.md)／[証明](stage7-claude/PROOFS.ja.md)／[負担分析](stage7-claude/BOTTLENECKS.ja.md)／[引継ぎ](stage7-claude/HANDOFF.ja.md)
- 第2回：[STATUS](stage7-claude/round2/STATUS.md)／[証明](stage7-claude/round2/PROOFS.ja.md)／[監査](stage7-claude/round2/AUDIT.ja.md)／[原典](stage7-claude/round2/LITERATURE.ja.md)／[比較](stage7-claude/round2/PROOF-COMPARISON.ja.md)／[反例](stage7-claude/round2/COUNTEREXAMPLES.ja.md)／[引継ぎ](stage7-claude/round2/HANDOFF.ja.md)
- [Stage 6統合報告](STAGE6-INTEGRATION.ja.md)

研究用TeX候補は現行原稿の入力にしない。Astraの追加投入は行っていない。
