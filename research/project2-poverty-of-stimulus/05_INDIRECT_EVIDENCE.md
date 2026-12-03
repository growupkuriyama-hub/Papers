# 05 T1：間接的証拠の十分性 — 何が言え、何が言えないか

## 0. 結論

- **学習器に依存しない形の T1 は不可能**（障壁を証明）。主条件 I1 では、平叙文（間接証拠）の分布が H・L・C の三つの世界で**完全に同一**なので、平叙文はどれだけあっても世界を区別する情報を持たない（命題 N(i)、補助統計量）。
- 間接証拠の役割は三つに限られる（すべて証明つき）：
  1. **台の役割**：複雑主語の平叙文（または関係節つき名詞句）が 1 例あれば、関係節を持たない文法は尤度ゼロになる。関係節を含む名詞句の範疇を作ることだけが、尤度を通じた正の役割。
  2. **H と L の選択には尤度上の役割がゼロ**（命題 N(ii)(iii)）。役割は事前分布・記述長を通じてのみ（命題 R、`06`）。
  3. **H と C の選択では、用法を結合する学習器では負の役割**：複雑主語の平叙文が増えると、疑問文での不在の罰則が増える（定理 E の系 E3・E5、`07`）。
- 学習器を固定した相対的な T1 は成り立つ：(A, B) ベイズ学習器が誤導されない十分条件 b ≥ A·ln(1 + (n_δ−1)/B) + A/B（系 E2）。この条件は観測可能な率 ρ_Q と事前パラメータだけで書け、「間接証拠が十分なら十分」という循環ではない。

## 1. 命題 N（中立性・補助統計量）[PROVED IN THIS RUN]

**Proposition N.** Fix θ_D, θ_Q, ν. Let w_H = (τ_H, θ_D, θ_Q), w_L = (τ_L, θ_D, θ_Q), w_C = (C, θ_D, 0).
(i) The declarative sample X has the same law under w_H, w_L, w_C and is independent of the question sample Y.
(ii) For every data set z = (x, y) in which no question has a complex subject, P_{w_H}(z) = P_{w_L}(z) = (1−θ_Q)^{m_Q} · P_{w_C}(z).
(iii) For any Bayes learner whose prior over (θ_Q, ν) is the same under H and L, the posterior odds of H against L equal the prior odds whenever k_Q = 0; they are +∞ if some question is in H-form and none in L-form, and 0 in the reverse case.

*Proof.* (i) is the definition of the worlds. (ii) A simple question y has a unique preimage t_y ∈ T_s under τ_H and under τ_L (F2(i),(iii)), and τ_H(t_y) = τ_L(t_y) = y (F2(ii)). Hence P_{w_H}(Y_i = y) = P_{w_L}(Y_i = y) = π_{θ_Q}(t_y) = (1−θ_Q)ν_s(t_y), while P_{w_C}(Y_i = y) = ν_s(t_y). Multiply over i and use (i). (iii) Integrate (ii) against the common prior; an H-form complex question has probability 0 under every L-world by F2(iii), and conversely. ∎

日本語での要点：単純主語の疑問文しか無いデータは、H の世界と L の世界で確率が一字一句同じ。平叙文はどの世界でも同じ分布。よって「間接的な統計証拠」は、尤度の意味では H と L の区別に一切寄与しない。R&C の n-gram の効果や PTR の文法比較で H が勝つのは、**モデルの事前分布（仮説空間・平滑化・記述長）**の効果である。

**新規性**：低い（識別不能性の定義の当てはめ）。価値は、POS の具体的な版で「平叙文は補助統計量」という形に正確に述べたことにある。

## 2. 補題 S（台の役割）[PROVED IN THIS RUN]

文法の仮説 G1⁻ = G1 から `NP → D N RC` を除いたもの、を考える。k_D ≥ 1（複雑主語の平叙文が 1 例）または関係節つき名詞句が VP 内に 1 例あれば、G1⁻ のもとでデータの確率は 0。よって関係節つき名詞句を名詞句の範疇に含めることは、間接証拠 1 例で強制される。

これは自明だが、**間接証拠が担える唯一の尤度上の正の役割**であることを強調しておく：それは「複雑主語の疑問文が作れるための部品」を与えるだけで、作り方（H か L か）も、作ってよいか（H か C か）も決めない。

## 3. 相対的な T1（定理 E の十分性の向き）

詳細と証明は `07_TRADEOFF.md`。要旨：

**Corollary E2 (sufficiency direction).** In a world w_H with question complex-subject rate ρ > 0, the MAP (A,B)-Bayes learner with prior log-odds b = ln(π_H/π_C) outputs "restriction" before its first direct example with probability exactly (1−ρ)^{m*(b)}, where m*(b) = min{m : Φ_{A,B}(m) > b}. With n_δ = ⌈ln(1/δ)/(−ln(1−ρ))⌉, this probability is at most δ whenever

  b ≥ A·ln(1 + (n_δ − 1)/B) + A/B.

そして H と L の選択は、π_H > π_L であれば全期間で H（命題 N(iii)）。

この意味で「直接診断例がゼロのまま、正しい構造依存の一般化を確率 1−δ 以上で行う」学習器が存在し、その条件は観測可能な量（ρ と、学習器の A, B, b）で書ける。ただし定理 C により、同じ学習器は世界 L と世界 C では必ず誤る（`06`）。

## 4. 依頼書の「成功の最低ライン」との照合

> 直接診断例なしの非自明な族について、競合する規則を含む自然な設定で、証明つきの識別／学習上界を得ること。

- 学習器非依存の「識別」は不可能であることを証明した（命題 N、定理 C）。これは最低ラインの否定ではなく、最低ラインが**原理的に達成不能**であるという障壁の証明である。
- 学習器族を固定した「学習上界」（誤導確率 (1−ρ)^{m*} と、それを δ 以下にする b の十分条件）は得た。ただし数学としては Beta–二項の計算であり、深くない（`10` で監査）。
