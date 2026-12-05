# 07 — Weber-noisy verification: density profiles, the boundary law, and dissociations (Route D/B)

## 日本語要約
近似数量システム（ANS）のウェーバー則（数の対数に一定幅の雑音）という**独立に確立した知覚制約**の下で、CQE 量化子を検証する最適誤り率を解析した。
主結果：(W1) 集合サイズ n→∞ の極限でのベイズ誤りは、量化子の**密度プロファイル** ρ（比率 p=a/n ごとの真の割合）だけで決まる連続問題の誤りに収束する。(W2) σ→0 の極限誤りは ∫min(ρ,1−ρ)。よって偶数（ρ≡1/2）は**どんな σ>0 でも漸近的に検証不能（誤り 1/2）**。(W3) ρ=1_S（境界 p_i が有限個）なら誤り = (2σ/√π)Σ p_i(1−p_i) + o(σ)（境界法則）。
帰結：ウェーバー頑健性は、オートマトン複雑性（偶数は 2 状態、most は非正則）とも、振動の有界性（Väänänen）とも、単調性とも**独立**（両方向の反例あり）。凸性は予測されない（端に境界をもつ非凸「10%未満か90%超」が凸「40–60%」や単調「most」より安い）。上下単調の非対称も予測しない。CON・QUANT は観測モデルに埋め込まれているので説明しない。**説明できるのは「密に振動する意味（parity, mod k）が単純限定詞にならない」ことと、「滑らかな Presburger 量化子の中で基数型（some, at least k, all）が最安」という二点のみ**（後者は ANS 経由の検証という仮定つき）。

## 1. Model (S2-W, CQE layer — CON/QUANT/EXT are *assumed* by the observation; see 03 §4)

Scene priors: a sequence (P_N)_N of *row mixtures*: P_N picks a size n from a distribution w_N supported on {n ≥ N}, then a uniform on {0,…,n}, b = n − a. (Single row n = N and "n uniform on [N, 2N]" (used in E2b) are special cases; the continuum statements use a general density g; g ≡ 1 here.)
Weber observation with noise σ > 0 and exact range s ≥ 0: a count k ≤ s is observed exactly, a count k > s as Y_k = log k + σZ, Z ~ N(0,1), independently for a and b.
*Ratio observer*: for a, b > s it observes only R = (log a + σZ₁) − (log b + σZ₂) = logit(a/n) + ε, ε ~ N(0, s²_σ), s_σ := σ√2. (Any verifier using both noisy counts does at least as well; numerically the two coincide asymptotically, E2b.)
err*_n(Q; σ) := inf_V P(V(O) ≠ Q(a, n−a)), the Bayes error.

**Definition (density profile).** Q (CQE) has density profile ρ: [0,1] → [0,1] (measurable) w.r.t. (P_N) if for every interval J ⊆ [0,1],
 P_N( a/n ∈ J and Q(a, n−a) ) → ∫_J ρ(p) dp (N → ∞).
(For a single row this reads (n+1)⁻¹·#{a ≤ n : a/n ∈ J, Q(a,n−a)} → ∫_J ρ.)
Examples: proportional Q_S(a,b) = [a/(a+b) ∈ S] has ρ = 1_S; *at least k* and *some* have ρ ≡ 1; *even* has ρ ≡ 1/2; *a is not a perfect square* has ρ ≡ 1.

Notation: ℓ = logit p, h(ℓ) := p(1−p) (density of ℓ when p is uniform), ρ̃(ℓ) := ρ(p), φ_s = N(0,s²) density,
F₁ := (h ρ̃) * φ_s, F₀ := (h(1−ρ̃)) * φ_s, and E(ρ; σ) := ∫_ℝ min(F₁, F₀) dx with s = σ√2.

## 2. Theorems

**Theorem W1 (asymptotic Bayes error) [PROVED IN THIS RUN].** If Q has density profile ρ w.r.t. (P_N) then for the ratio observer and every σ > 0, every fixed s,
 lim_{N→∞} err*_{P_N}(Q; σ) = E(ρ; σ).

*Proof.* Scenes with a ≤ s or b ≤ s have P_N-mass ≤ 2(s+1)/(N+1) → 0, so they change the Bayes error by o(1). For the remaining scenes R has density φ_s(x − λ) with λ = logit(a/n), which depends on the scene only through a/n. Hence err* = ∫ min(F₁ᴺ, F₀ᴺ) dx + o(1), where F_qᴺ(x) = ∫ ψ_x dμ_qᴺ, μ₁ᴺ := law under P_N of a/n restricted to {Q(a,n−a), s<a<n−s} (μ₀ᴺ likewise for ¬Q) and ψ_x(p) := φ_s(x − logit p), extended by ψ_x(0) = ψ_x(1) = 0; ψ_x is continuous and bounded on [0,1]. By the density-profile hypothesis μ₁ᴺ(J) → ∫_J ρ for every interval J (the removed edge scenes have mass O(1/N)); since the limit is absolutely continuous, convergence on intervals implies weak convergence on [0,1] (approximate a continuous function uniformly by step functions on intervals). Thus F₁ᴺ(x) → ∫₀¹ ψ_x(p) ρ(p) dp = ∫ φ_s(x − ℓ) h(ℓ) ρ̃(ℓ) dℓ = F₁(x) (substitute p = 1/(1+e^{−ℓ}), dp = h dℓ). The total masses converge (∫F₁ᴺ = μ₁ᴺ([0,1]) → ∫ρ = ∫F₁), so Scheffé's lemma gives F₁ᴺ → F₁ in L¹; same for F₀. Finally |min(u,v) − min(u′,v′)| ≤ |u−u′| + |v−v′| gives ∫min(F₁ᴺ,F₀ᴺ) → ∫min(F₁,F₀). ∎

*Remark.* For single-row priors a profile may fail to exist (e.g. thresholds depending on n mod 2); row mixtures over growing windows average such effects, which is the realistic case (set sizes vary). Under the ratio observer the size n is never seen, so the average is the correct target.

**Theorem W2 (vanishing noise) [PROVED IN THIS RUN].** lim_{σ→0} E(ρ; σ) = ∫₀¹ min(ρ, 1−ρ) dp. In particular E(ρ;σ) → 0 iff ρ ∈ {0,1} a.e., and if ρ ≡ 1/2 then E(ρ; σ) = 1/2 for **every** σ > 0.

*Proof.* hρ̃ and h(1−ρ̃) are in L¹(ℝ) and φ_s is an approximate identity, so F_q → hρ̃, h(1−ρ̃) in L¹ as s → 0; apply the Lipschitz property of min and ∫ h min(ρ̃,1−ρ̃) dℓ = ∫₀¹ min(ρ,1−ρ) dp. If ρ ≡ 1/2 then F₁ = F₀ and ∫min(F₁,F₀) = ∫F₁ = 1/2. ∎

**Theorem W3 (boundary law) [PROVED IN THIS RUN].** Let ρ = 1_S where S ⊆ [0,1] is a finite union of intervals whose boundary points inside (0,1) are p₁ < … < p_k (boundary points at 0 or 1 are allowed). Then
 E(1_S; σ) = (2σ/√π) · Σ_{i=1}^k p_i(1 − p_i) + o(σ) (σ → 0).
For a scene density g on (0,1), continuous and positive at the p_i and bounded, the same holds with h = g·p(1−p), i.e. cost Σ g(p_i) p_i(1−p_i).

*Proof.* Write u_i = logit p_i, s = σ√2 and use ∫₀^∞ Φ̄ = 1/√(2π), ∫_ℝ min(Φ(t),Φ(−t)) dt = √(2/π).
Upper bound: take the plug-in rule V(x) = 1[x ∈ logit(S)]. A point ℓ in a component (u_j, u_{j+1}) of the partition is misclassified with probability ≤ Φ̄((ℓ−u_j)/s) + Φ̄((u_{j+1}−ℓ)/s). Summing, error ≤ Σ_i s ∫_ℝ h(u_i + s t) Φ̄(|t|) dt, and by dominated convergence (h bounded, continuous at u_i) this is s·√(2/π)·Σ_i h(u_i) + o(s).
Lower bound: fix δ less than half the minimal gap between the u_i, put m_i(δ) = min_{|ℓ−u_i|≤δ} h. On W_i = [u_i−δ, u_i+δ], with x = u_i + s t and the orientation where S lies to the right of u_i,
 F₁(x) ≥ m_i [Φ(δ/s − t) − Φ(−t)] ≥ m_i [Φ(t) − Φ̄(δ/(2s))] and F₀(x) ≥ m_i [Φ(−t) − Φ̄(δ/(2s))] for |t| ≤ δ/(2s).
Hence ∫_{W_i} min(F₁,F₀) ≥ s m_i ( ∫_{|t|≤δ/(2s)} min(Φ(t),Φ(−t)) dt − (δ/s) Φ̄(δ/(2s)) ) = s m_i (√(2/π) − o(1)). The windows are disjoint, so E ≥ s √(2/π) Σ m_i(δ) − o(s); let δ → 0. With s = σ√2, s√(2/π) = 2σ/√π and h(u_i) = g(p_i) p_i(1−p_i). ∎

**Independent numerical checks** (10, E2/E2b): the convolution-computed E vs the law deviates by < 1.5% for σ ≤ 0.2 (H2 met); the finite-n Bayes accuracy of the *full* two-count observer converges to the ratio-observer limit (most: 0.9581 at N = 200 vs 0.9580 limit at σ = 0.15); *even* → 0.506 at n ∈ [200, 400].

## 3. Corollaries (dissociations) [PROVED IN THIS RUN, from W1–W3 and 04]

**C1 (automata complexity ⟂ Weber verifiability).** *even* (2-state permutation automaton) has asymptotic error 1/2 for every σ > 0; *most* (not FA-recognizable) has asymptotic error σ/(2√π) + o(σ). Any account ranking meanings by automaton size predicts the opposite order.

**C2 (oscillation and monotonicity ⟂ Weber verifiability).**
(i) Q_sq := "a is not a perfect square" is unboundedly oscillating (hence by Väänänen's Thm 8 not definable from monotone quantifiers) but ρ ≡ 1, so its asymptotic error is 0 for every σ.
(ii) Q_alt := right-MON↑ with threshold f(n) = ⌈n/3⌉ for even n and ⌈2n/3⌉ for odd n (Presburger, sw_n ≤ 1). Under P_N = "n uniform on [N, 2N]" it has ρ = 0 on [0,1/3), 1/2 on [1/3,2/3), 1 on [2/3,1]; by W1–W2 (ratio observer) its error tends to 1/6 as σ → 0. A monotone, boundedly oscillating quantifier that is not Weber-robust.
So Weber-robustness is neither implied by nor implies bounded oscillation or monotonicity; the relevant invariant is the density profile.

**C3 (convexity is not predicted).** Uniform g: cost(edge: (0,0.1)∪(0.9,1)) = 0.18 < cost(most) = 0.25 < cost(center: [0.4,0.6]) = 0.48. A non-convex meaning is cheaper than a monotone and a convex one. (E2, P-large: edge 0.975 > most 0.960 > center 0.923 at σ = 0.15.)

**C4 (no ↑/↓ asymmetry).** cost(S) = cost(complement of S); with g symmetric, cost is invariant under p ↦ 1−p. The observed advantage of *at least 3* over *at most 2* (Ramotowska et al. 2026) is outside the model (authors attribute it to zero-target trials).

**C5 (smooth semilinear meanings).** By Lemma A1 (04), every smooth Presburger CQE quantifier has ρ = 1_{[α,1]} (α ∈ [0,1] ∩ ℚ), hence is Weber-robust with cost α(1−α), which vanishes exactly for α ∈ {0,1}: the cardinal / co-cardinal family (*some, at least k, all, all but k*). Proportional ones (*most*: α = 1/2) pay the maximal single-boundary cost under uniform g.

## 4. What is and is not explained

- Explained, *conditionally on* "simple determiners are verified through the approximate number system for large sets" (an interface hypothesis from the ANS literature, not proved here): absence of dense-oscillation determiners (parity, mod k) despite trivial automata — C1/W2.
- Not explained: MON over CONV (C3), ↑ over ↓ (C4), CON and QUANT (built into the observation), order-based meanings (*first 3*) — the model has no position perception.
- Numerals ("exactly 17") are not Weber-verifiable either; they are verified by exact counting. The theory therefore needs a principled line between ANS-verified determiners and counting-verified numerals; we do not supply one.

## 5. Novelty status (honest)

The ingredients are classical (Bayes risk under Gaussian noise; Scheffé; small-noise asymptotics). ANS-based verification of *most* is established (Pietroski, Lidz, Halberda et al.; Deschamps et al. 2015 [ABSTRACT ONLY]); Gierasimczuk et al. 2023 simulate ANS effects on emergent convexity/monotonicity. **What we did not find in the literature we could read:** the density-profile limit theorem, the boundary law as a semantic cost, and the dissociation corollaries C1–C3 (in particular that Weber-robustness is independent of bounded oscillation and of monotonicity). This is "not found", not "proved new".
