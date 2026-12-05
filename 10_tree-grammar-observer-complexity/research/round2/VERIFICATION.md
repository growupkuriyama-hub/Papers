# Round 2 検証記録

再現手順（research/round2/tools で実行、Python 3、外部ライブラリ不要）：
- `python3 -I survey4.py` → results/survey4.json
- `python3 -I survey_ext.py CH`（CH = 0..7）→ results/survey_ext_CH.*
- `python3 -I survey_perturb.py CH`（CH = 0..5）→ results/survey_perturb_CH.*
- `python3 -I exp_solvable3.py CH 2`（CH = 0,1）→ results/solvable3_CH.*
- `python3 -I exp_solvable4.py CH N KIND`：(0,1000,random)、(0,600,over2x2)、(1,3000,over2x2)、(0,2000,over3)
- `python3 -I exp_abelian_kappa3.py`、`exp_abelian_defcheck.py`、`exp_tc_crosscheck3.py`

自己確認：
- Theorem 3.14 の証明は項条件の 1 回の適用のみ。switch 配置の他の穴を底に固定したものは線形多項式（パラメータは B の元）であり、定義の範囲内。
- Corollary 3.15 の各段で実現対の数は ≤ mq（商代数の元数 ≤ q）。最上段（1 元代数）では τ = θ。
- 「可解 ⇒ 線形可解」：項条件を線形多項式に制限するだけ。導来列による可解性と鎖による定義の同値性は、
  C(α,α;δ) の単調性と、δ ≤ α のとき C(α,α;δ) ⇔ A/δ で C(α/δ,α/δ;0) であること（A/δ の多項式は A の多項式から誘導される）による。
- A5 の反例：π(1,1,1) = 1 = π(1,k,k⁻¹)、π(g,1,1) = g ≠ kgk⁻¹ = π(g,k,k⁻¹)（g,k 非可換）。
- 計算は分類器の既存の E/P 証明書をそのまま用い、新しい定理は計算結果の説明として整合（κ_ϑ ≤ s の違反 0）。
