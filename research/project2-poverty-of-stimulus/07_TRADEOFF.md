# 07 T3：刺激と事前制約の交換法則

## 0. 結論

H と C（一般化するか、制限するか）の選択について、間接証拠・直接証拠・事前バイアス・データ量の関係を**閉じた式**で与えた。

- 不在の罰則は Φ_{A,B}(m) = Σ_{j<m} ln(1 + A/(B+j)) = ln[(A+B)^{(m)} / B^{(m)}]（上昇階乗の比）で厳密に決まり、A·ln(1 + m/(A+B)) ≤ Φ ≤ A·ln(1 + (m−1)/B) + A/B。
- 誤導確率は厳密に (1−ρ)^{m*(b)}。誤導されないために必要十分に近いバイアスは b* ≈ A·ln(1 + ln(1/δ)/(Kρ))、K ∈ [B, A+B]。
- 平叙文 1 例の限界効果は厳密に計算できる：複雑主語の平叙文 1 例は罰則を **ちょうど ln(1 + m_Q/(A+B)) nat 増やす**（結合型学習器）。間接的な正の証拠が、間接的な負の証拠を強める。
- この交換は学習器非依存の下界（定理 C の (C2)）と一致し、MAP 学習器は下界の曲線上にある。

H と L の選択（構造依存性そのもの）には交換法則が**無い**：データは事前オッズを一切動かさない（命題 N）。

## 1. 定理 E（不在の罰則）[PROVED IN THIS RUN]

**Theorem E.** Suppose that under H (and under L) the posterior predictive law of θ_Q given the declarative sample is Beta(A, B) with A, B > 0, and that under C, θ_Q ≡ 0; the nuisance part ν has a common prior. Then for every data set with k_Q = 0 and m = m_Q,

  Φ_{A,B}(m) := ln [P(Z | C) / P(Z | H)] = Σ_{j=0}^{m−1} ln(1 + A/(B + j)) = ln Γ(A+B+m) − ln Γ(B+m) − ln Γ(A+B) + ln Γ(B),

and, for m ≥ 1,

  A·ln(1 + m/(A+B)) ≤ Φ_{A,B}(m) ≤ A·ln(1 + (m−1)/B) + A/B.

Moreover Φ_{A,B}(m) is strictly increasing in m and in A, and strictly decreasing in B (m ≥ 1). Also P(Z | H) = P(Z | L) (Proposition N).

*Proof.* Conditionally on the declaratives and on ν, a simple question has probability (1−θ_Q)ν_s(t) under H and ν_s(t) under C; the ν-factors are identical and cancel after integrating against the common prior. Hence P(Z|H)/P(Z|C) = E[(1−θ_Q)^m] with θ_Q ~ Beta(A, B), which equals B(A, B+m)/B(A, B) = Γ(B+m)Γ(A+B)/(Γ(B)Γ(A+B+m)) = ∏_{j<m} (B+j)/(A+B+j). Taking −ln gives the sum. For the bounds use x/(1+x) ≤ ln(1+x) ≤ x with x = A/(B+j): the lower terms are A/(A+B+j) ≥ ∫_j^{j+1} A/(A+B+t) dt, summing to A·ln((A+B+m)/(A+B)); the upper terms sum to A/B + Σ_{j=1}^{m−1} A/(B+j) ≤ A/B + ∫_0^{m−1} A/(B+t) dt. Monotonicity: each summand is positive, increasing in A and decreasing in B. ∎

数値確認：有限和と lgamma 形が 5 組で一致、上下界も成立（`code/exchange_law.py` 1/2）。

### 1.1 三つの学習器の (A, B)

| 学習器 | (A, B) | 根拠 |
|---|---|---|
| 非結合 (U) | (α, β) | θ_Q は平叙文と独立 |
| 結合 (T) | (α + k_D, β + m_D − k_D) | θ_Q = θ_D の事後分布 |
| 中心化 (K) | (κρ̂_D, κ(1−ρ̂_D)) | θ_D をプラグイン `[CONDITIONAL]` |

**Corollary E3（漸近形）.**
- (U) A, B 固定、m → ∞：Φ = A·ln m + ln(Γ(B)/Γ(A+B)) + O(1/m)。**対数的**。
- (T) m_D → ∞, k_D/m_D → ρ_D、m 固定：各項 → −ln(1−ρ_D)、よって Φ → m·ln(1/(1−ρ_D)) ≈ m ρ_D。**線形**（θ_Q = ρ_D を知っている学習器と同じ）。
- (K) Φ ≈ κρ_D·ln(1 + m/κ)：m ≪ κ で線形 mρ_D、m ≫ κ で対数 κρ_D ln(m/κ)。κ が線形相と対数相の切り替わり点。
（いずれも定理 E の上下界から直ちに従う。数値は `exchange_law.py` 4：比 1.000–1.04。）

## 2. 平叙文 1 例の限界効果 [PROVED IN THIS RUN]

**Corollary E5 (exact marginal value of one declarative, tied learner).** For the tied learner with current (A, B) and question exposure m ≥ 1:
- adding one complex-subject declarative ((A, B) → (A+1, B)) increases the absence penalty by exactly ln(1 + m/(A+B)) nats;
- adding one simple-subject declarative ((A, B) → (A, B+1)) changes it by ln(1 + m/(A+B)) − ln(1 + m/B) < 0;
- replacing a simple by a complex declarative ((A, B) → (A+1, B−1)) increases it by exactly ln(1 + m/(B−1)) (B > 1).

*Proof.* Φ_{A,B}(m) = Σ_{j<m} [ln(A+B+j) − ln(B+j)]. Each change is a telescoping difference: Σ_{j<m}[ln(A+B+1+j) − ln(A+B+j)] = ln((A+B+m)/(A+B)); similarly for the others. ∎

**解釈**：結合型の学習器にとって、複雑主語の平叙文（間接的な正の証拠）は、疑問文での不在を「より意外な不在」に変え、制限 C への傾きを強める。1 例あたりの効果は ln(1 + m_Q/m_D) nat 程度。**間接証拠が多いほど一般化しにくくなる**という、直観に反する予測を与える（`08` の実験 E1）。

## 3. 誤導確率と臨界バイアス [PROVED IN THIS RUN]

MAP 学習器（π_H > π_L を仮定）：H と L の比は常に π_H/π_L（命題 N）。H と C については、b := ln(π_H/π_C) として、k_Q = 0 かつ Φ(m) > b のとき C を出力する。m*(b) := min{m : Φ_{A,B}(m) > b}。

**Corollary E1 (recovery time).** B·(e^{b/A − 1/B} − 1) + 1 < m*(b) ≤ ⌊(A+B)(e^{b/A} − 1)⌋ + 1 (the left inequality when b > A/B).

*Proof.* From the upper bound of Theorem E, Φ(m) > b forces A·ln(1 + (m−1)/B) + A/B > b. From the lower bound, any m > (A+B)(e^{b/A} − 1) satisfies Φ(m) > b. ∎

**Corollary E2 (misleading probability).** In a world w_H with rate ρ, the MAP learner outputs C at some time before its first complex-subject question with probability exactly (1−ρ)^{m*(b)}. With n_δ := ⌈ln(1/δ)/(−ln(1−ρ))⌉, this probability is ≤ δ iff m*(b) ≥ n_δ, which
- holds whenever b ≥ A·ln(1 + (n_δ − 2)/B) + A/B, and
- implies b ≥ A·ln(1 + (n_δ − 1)/(A+B)).
The exact critical value is b*(δ) = Φ_{A,B}(n_δ − 1).

*Proof.* Let N be the index of the first complex question; P(N > n) = (1−ρ)^n. Before N, k_Q = 0, so the learner outputs C at time m < N iff m ≥ m*(b). Thus it is misled before N iff N > m*(b). The equivalence with n_δ is by definition of n_δ. The two conditions follow from Corollary E1 (sufficiency: Φ(m) ≤ A·ln(1+(m−1)/B) + A/B ≤ b for all m ≤ n_δ − 1; necessity: m*(b) ≥ n_δ and the upper bound of E1). Since Φ is increasing, m*(b) ≥ n_δ iff Φ(n_δ − 1) ≤ b. ∎

Monte Carlo（各 4,000 回）と厳密値の一致：例えば非結合 b = 9 で厳密 0.6669 対 0.6580、結合 b = 9 で 0.5310 対 0.5310（`exchange_law.py` 6）。

**Corollary E4（最適性）.** 定理 C (C2) より、どの学習器も各 m で P_{w_H}(f_m ≠ H) + P_{w_C}(f_m ≠ C) ≥ (1−ρ)^m。MAP 学習器は m = m*(b) で P_{w_C}(誤り) = 0, P_{w_H}(f_m ≠ H) = (1−ρ)^{m*} を達成するので、この下界の曲線上にある。つまり「世界 C で m* 回目までに制限を学ぶ」ことと「世界 H で確率 (1−ρ)^{m*} 以上で誤導される」ことは、**どの学習器にとっても**交換関係にあり、ベイズのバイアス b はその曲線上の位置を m*(b) ≈ K(e^{b/A} − 1) で決めるだけである。

## 4. 交換表（各証拠の価値、nat 単位、事後対数オッズへの寄与）

| 証拠 | H : L | H : C（結合型 T） | H : C（非結合型 U） |
|---|---|---|---|
| H 形の複雑主語疑問文 1 例 | +∞ | +∞ | +∞ |
| 単純主語の疑問文（j 番目） | 0 | −ln(1 + A/(B+j)) | −ln(1 + α/(β+j)) |
| 複雑主語の平叙文 1 例（疑問文 m 例の時点） | 0 | **−ln(1 + m/(A+B))** | 0 |
| 単純主語の平叙文 1 例 | 0 | +[ln(1 + m/B) − ln(1 + m/(A+B))] | 0 |
| 事前バイアス | b_HL（永久に不変） | b | b |

（表の各値は定理 E・系 E5 から。複雑主語の平叙文の「正の役割」は補題 S の台の形成だけで、尤度比には現れない。）

## 5. 数値例（`code/critical_bias_table.py`、δ = 0.05）

ρ_Q = 5×10⁻⁴ は L&Y の複雑主語 wh 疑問文の率を代用した `[CONDITIONAL]`。ρ_D は**未測定**で、表は仮定値。

| 学習器 | (A, B) | b*（nat） | b*（bit） |
|---|---|---:|---:|
| 非結合 α = β = 1 | (1, 1) | 8.70 | 12.6 |
| 結合 ρ_D = 5×10⁻⁴（= ρ_Q）, m_D = 10⁵ | (51, 99951) | 2.97 | 4.3 |
| 結合 ρ_D = 2×10⁻³（4 倍）, m_D = 10⁵ | (201, 99801) | 11.70 | 16.9 |
| 結合 ρ_D = 10⁻²（20 倍）, m_D = 10⁵ | (1001, 99001) | 58.51 | 84.4 |
| 中心化 κ = 1000, ρ_D = 2×10⁻³ | (2, 998) | 3.89 | 5.6 |

読み方：用法を構文間で結合する学習器では、必要なバイアスはおよそ (ρ_D/ρ_Q)·ln(1/δ) nat（m_D ≫ n_δ のとき。系 E3 (T) と E2）。平叙文と疑問文で複雑主語の率が近ければ数 nat で足り、疑問文のほうが 20 倍稀なら約 60 nat（ほぼ硬い制約）が要る。

## 6. 依頼書の最低ラインとの照合

> 抽象的な情報理論だけでなく、T1/T2 と共有する現象で定量的な比較ができること。

- 達成：同じ玩具族・同じ三世界で、上界（E2 の十分条件）と下界（C2）が一致する曲線を得た。量は「期待直接例数 μ = mρ」「(A, B)」「b」で、すべて観測可能量か学習器のパラメータ。
- 不足：指数→多項式のような相転移は無い。式の中身は Beta–二項の計算で、数学的には浅い。「ある独立の構造原理が学習資源をどれだけ節約するか」は、H/C については b ↔ m*(b) ≈ K(e^{b/A} − 1)（非結合で指数的、結合で線形に近い）として答えたが、H/L については「データは何も節約しない、節約するのはバイアスだけ」という答えになる。
