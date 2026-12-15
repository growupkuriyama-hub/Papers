# Stage 6 統合・研究索引（2026-12-15）

基準 main: `9159c249855ede270a728d0c31eb7aaa4eb73e9c`。英日原稿の変更を第5節・付録C.1・証明の部品表・参考文献に限定した。旧版は[基準コミット](https://github.com/growupkuriyama-hub/Papers/tree/9159c249855ede270a728d0c31eb7aaa4eb73e9c/13_arity-and-positive-evidence)で参照できる。三つの研究ディレクトリは元のGit treeのまま保存した。

## 採用した証明経路

| 採用 | 本文の変更 | 主要な確認 |
| --- | --- | --- |
| E1–E3（[第3回・直接分解](stage6-gpt/ROUND3-DIRECT-DECOMPOSITION.ja.md)） | WidthとOne decompositionを一補題へ統合 | 独立変更の到達集合、状態の反復、露出冪等元、原始根、最終出現による分解 |
| A4/D1/D2（[第1回](stage6-gpt/STAGE6-RESEARCH.ja.md)） | 二箇所の変更から像の大きさの降下を得る直接帰納法 | 二箇所の実編集長2F+H0、像の包含・等濃度、元の木での帰納と複製、長さ予算 |
| A3（同上） | 付録C.1の先頭の未変更片を省く | 出現と同型を保証した消去、d−pでの可換性、m片の独立変更、同長の分布表示 |

E2では反復区間の元の積aと全変更積bから、冪等元e=a^ωとk=(ebe)^ωを取る。到達集合の閉性により未変更接尾部を付けたときの検査の差が保証される。旧因子化森とその高さ定理、I内外の分解を不要にした。Restricted testsは増大度分類で使うので維持する。D2は同じ上界のまま窓の最小化を省く。A3は距離差での可換性だけを使い、階乗を固定定数として残す。旧証明より短いこと自体ではなく、操作と依存関係が少ないことを採用理由とした。

## 保留・保存

- L1–L3、R1–R4、T1–T4、W1/W4、部分作用の表現、全反例・原典照合は研究記録に残した。R1–R4は格子整列と二種類の予算の追加を要するので、今回はA3を採用した。T3の改善指数は上界を変更しないという方針から不採用。追加の一般化は本文に増やさない。
- Claude独立探索の層状下界族、指数型上界、未証明B-stepも保存。既存radix下界との重複・新規性、証明の全称妥当性は別の監査課題とし、本文に採用しない。
- 旧Astraの準備研究・問題票を保存。各研究STATUSは当時の記録として改変しない。

## 保持する結論・検証の範囲

主定理、学習保証、指数下界、対角代表長 O_s(N^4 τ^3)、証拠費用 O_s(|G|^5 T_G^3)（次数8）、一般局所周期 O_{s,A}((N²P²)^ℓ) は変更しない。Widthは中間補題として削除し、旧証明と代替証明は研究資産に残す。英日でラベル・文献キー・独立行数式の静的整合を確認し、既存有限検査のコードは変更せず保存出力の整合項目のみ更新する。TeXの実コンパイル・全Python有限検査・Lean再検証は本統合セッションでは行っていない。既存Leanの検証記録は423ea732を対象とし、現行証明の再形式化完了を意味しない。独立した人間による査読も未実施。PDFは既存main用ワークフローで生成する設定を維持した。査読負担137の数値は未再評価。

## 全研究成果への入口

| 研究 | 保存元の先端 | 索引 |
| --- | --- | --- |
| 旧Astra準備 | 841a716f624d4c7eeeb977ba5974fdf2e51d5a96 | [STATUS](stage6-preparation/STATUS.md)・[PILOT](stage6-preparation/PILOT.ja.md)・[独立探索問題票](stage6-preparation/BLIND-START.ja.md) |
| GPT第1〜3回 | 0a2d3e1de0e7aa1008212361865c757d95fcc63d | [STATUS](stage6-gpt/STATUS.md) |
| Claude独立探索 | 72cd94c8a9139964ca9f06509ac77f99749d2e4e | [STATUS](stage6-claude-independent/STATUS.md)・[RESULTS](stage6-claude-independent/RESULTS.ja.md)・[反例](stage6-claude-independent/COUNTEREXAMPLES.ja.md) |

- [第1回証明](stage6-gpt/STAGE6-RESEARCH.ja.md)・[局所モノイド](stage6-gpt/LOCAL-MONOID.ja.md)
- [第2回証明](stage6-gpt/ROUND2-RESEARCH.ja.md)・[監査](stage6-gpt/ROUND2-AUDIT.ja.md)・[反例](stage6-gpt/ROUND2-COUNTEREXAMPLES.ja.md)・[文献](stage6-gpt/ROUND2-LITERATURE.ja.md)
- [第3回証明](stage6-gpt/ROUND3-RESEARCH.ja.md)・[幅](stage6-gpt/ROUND3-WIDTH.ja.md)・[直接分解](stage6-gpt/ROUND3-DIRECT-DECOMPOSITION.ja.md)・[候補比較](stage6-gpt/ROUND3-PROOF-COMPARISON.ja.md)・[引継ぎ](stage6-gpt/ROUND3-HANDOFF.ja.md)

次の課題：新証明のLean対応、PDF検品、低ランク帰還・Crossingの根本的置換。Astraの追加投入は行っていない。
