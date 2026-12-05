# 10 — Tree Grammar Observer Complexity

**新規論文研究ディレクトリ（CY-D / 2026-12-05）**

暫定題目: **Polynomial and Exponential Witness Bounds for Tree Grammars under Finite-Algebra Typing**

木文法で多項式上界と指数下界を証明する。02-v3/v4/v5 の有限代数的観測と特徴データの量的理論を、まず正規木文法に発展させる。最終的には Yoshinaka (2015) の一般化された Σ 文法に対する独立した量的理論を目指す。

## ファイル
- [main.tex](main.tex): 英文論文の初期骨格。問題設定、代表木の厳密な分離例、加法的有限群の上界の暫定証明。
- [RESEARCH_PLAN.md](RESEARCH_PLAN.md): 研究の範囲、証明課題、先行研究監査、到達目標。
- [PROGRESS.md](PROGRESS.md): 逐次記録。

## 現在の状態
- 同じ2元集合上のAND/XOR observerによる最短代表木の指数対線形分離を記録。
- 有限アーベル群上の加法的演算について、通常の厚さから型別代表木のサイズを多項式に抑える証明案を記録。独立検証・新規性確認は未実施。
- 代表長から特徴データの上界への移送、学習者一般の特徴データ下界は未証明。
- Σ文法全体への拡張は将来課題。木文法での完全分類は今回の第一段階の先に置く。

金沢・吉仲のEXREG等の個別未解決問題を研究対象にしない。一般分布学習の枠組みを背景として、栗山独自の有限代数的観測・代表長・特徴データ複雑性を研究する。

関連記録: [CY-D](../project2-clark-yoshinaka-motivation/D_COMPUTATIONAL_COMPLEXITY.md)、[02-v3](../02-v3-cfg-typing-classification/main.tex)、[02-v4](../02-v4-fixed-s-mcfg/main.tex)、[02-v5](../02-v5-mcfg-regular-skeletons/main.tex)。

本ディレクトリは研究開始用であり、完成論文・投稿用原稿ではない。
