# 10 — Tree Grammar Observer Complexity

**新規論文研究ディレクトリ（CY-D / 2026-12-05）**

暫定題目: **Polynomial and Exponential Witness Bounds for Tree Grammars under Finite-Algebra Typing**

木文法で多項式上界と指数下界を証明する。02-v3/v4/v5 の有限代数的観測と特徴データの量的理論を、まず正規木文法に発展させる。最終的には Yoshinaka (2015) の一般化された Σ 文法に対する独立した量的理論を目指す。

## ファイル
- [main.tex](main.tex): 英文論文（Round 1 改訂版）。
- [RESEARCH_PLAN.md](RESEARCH_PLAN.md): 研究の範囲、証明課題、先行研究監査、到達目標。
- [PROGRESS.md](PROGRESS.md): 逐次記録。

## 現在の状態（2026-12-06 Round 2 後）
- `main.tex` を全面改訂（29頁、コンパイル済み）。証明付きで掲載：
  - Theorem 3.6：線形群 observer（アーベルなら affine）で τ ≤ θ + (κ−1)μ(1+(r−1)θ)（非可換群の線形語演算まで拡張）。
  - Theorem 3.9：2 元代数の代表長二分法（affine ⇔ 多項式、非 affine ⇒ 指数族）。
  - Theorem 4.2–4.4：型付き再構成器 B_h の健全性・単調性・更新時間、特徴標本の総ノード数上界（Yoshinaka 2015 の特殊化に近い移送補題）。
  - Theorem 5.3 / 5.9：2 元 AND observer で、任意の set-driven learner の特徴標本・任意の learner の locking sequence に 2^{n+1}−1 ノードの木が必要（文法 O(n)、θ = n+1）。XOR では多項式（Cor 5.4）。unary 記号なしの署名 {a,b,f}（Prop 3.1 と同じ）でも marker 族で同じ下界（Thm 5.9、Cor 5.10）。
  - Lemma 5.11（役割補題）と Theorem 5.13 / Corollary 5.14：署名 {a,b,f} の 2 元 observer で、affine ⇔ 代表長多項式 ⇔ 学習データ多項式（非 affine なら学習者一般に指数下界）。
  - Theorem 5.15 / Corollary 5.16：上記を任意の署名に拡張（2 元 observer の完全分類）。
  - Definition 5.17 / Theorem 5.18 / Corollary 5.19：任意の有限 observer で conjunctive context（値が R に入る ⇔ 両引数が R に入る 2 文脈、部分集合に相対的なものも含む）があれば学習者一般に指数下界。
  - Theorem 3.10 / Proposition 3.11：P の一般的十分条件（cancellation number κ_D、cost ranking）。Proposition 3.12 / Theorem 3.13：layered cancellation と congruence criterion。Proposition 5.20 / Theorem 5.21：判定手続きと、3 元・二項演算・全定数の 19683 演算の完全な計算機援用分類（E 18606 / P 1077、未認定 0）。
  - Theorem 3.14 / Lemma 3.16 / Corollary 3.15（Round 2–3）：逐次アーベル合同（順序つき項条件、線形多項式のみ）は多項式上界を保つ（κ_ϑ ≤ 類サイズ）。アーベル合同と群語拡大の層がこれに当たり、逐次可解（可解な代数、線形群 observer、その反復拡大）な observer は P。Σ_3 では P ⇔ 可解（計算）。A5 は非可解だが逐次可解。
  - Lemma 5.22 / Theorem 5.23（Round 4）：半群 observer（結合的二項演算＋全定数）の完全分類。P ⇔ 逐次可解 ⇔ conjunctive context なし ⇔ 全冪等元が最小イデアルに入る ⇔ local group。任意サイズで Open 7.1 が成立する族。
  - Theorem 3.17 / Corollary 3.18（Round 5）：消約的な層（基本平行移動が類上で単射）は κ_ϑ ≤ 1 + r^{s−2}。全 quasigroup は P。4 元 quasigroup 576 個中 384 個は非可解だが P。逐次アーベル層と消約的層の混合列で P。非可解 4 元 quasigroup は逐次可解でもなく（Example 3.19）、二種類の層は独立。
  - Proposition 5.21 / 5.25（Round 6）：二元集合上の conjunctive context は q の多項式時間で判定可能（Σ_3 の指数的 observer の 18582/18606 がこれを持つ）。可換冪等 observer は 4 元以下で「P ⇔ quasigroup」（計算機援用）、一般には予想。
- Round 1 の研究記録・実験・査読・判定は [research/round1/](research/round1/)。
- Round 2（Open 7.1：4 元の調査、可解性定理）は [research/round2/](research/round2/)、Round 3（群的層との統一）は [research/round3/](research/round3/)、Round 4（半群 observer の分類）は [research/round4/](research/round4/)、Round 5（消約的な層・quasigroup）は [research/round5/](research/round5/)、Round 6（二元 context・可換冪等）は [research/round6/](research/round6/)。判定は GO（独立論文として、外部査読前）。
- 未解決：一般の有限 observer で「P ⇔（相対）conjunctive context なし」か（Open 7.1；Σ_3 と 4 元の標本では成立し、そこでは可解性とも一致。一般には「conjunctive context なし ⇒ 逐次アーベル層と消約的層の合同列が存在」か）、Σ 文法への移送、LSG04 Theorem 3.4 の原典確認。

金沢・吉仲のEXREG等の個別未解決問題を研究対象にしない。一般分布学習の枠組みを背景として、栗山独自の有限代数的観測・代表長・特徴データ複雑性を研究する。

関連記録: [CY-D](../project2-clark-yoshinaka-motivation/D_COMPUTATIONAL_COMPLEXITY.md)、[02-v3](../02-v3-cfg-typing-classification/main.tex)、[02-v4](../02-v4-fixed-s-mcfg/main.tex)、[02-v5](../02-v5-mcfg-regular-skeletons/main.tex)。

本ディレクトリの原稿は研究草稿であり、投稿用原稿ではない（新規性監査未完、AI 利用の開示は投稿先方針に合わせて後日確定）。
