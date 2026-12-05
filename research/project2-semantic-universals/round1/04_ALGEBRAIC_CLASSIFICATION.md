# 04 — Algebraic classification (Route A)

## 日本語要約
ルート A は**ほぼ既知の領域に落ちた**。新規に証明したのは二つの補題で、いずれも民間伝承（folklore）レベルの可能性が高い：
- A2：有限モノイドで認識される（= 有限オートマトンで計算可能な）右上向き単調 CQE 量化子は、閾値が行の両端から定数以内（Väänänen の「有界単調」）。比率型（most）は有限状態では不可能。
- A1：滑らかな（smooth）Presburger 定義可能量化子は**唯一の漸近比率 α** を持ち、閾値 = αn + 有界な周期補正。基数型（α=0,1）と比率型（0<α<1）の二種類しかない。
語彙化の説明力：A1 は「some/at least k/all/most」型の分類を与えるが、単調性そのものは仮定（smooth ⊂ MON）なので普遍性の説明ではない。§07 C5 で知覚雑音と結合して初めて使われる。

All statements are in the CQE layer Ω₂ (03 §4).

**Lemma A2 (recognizable ∩ right-MON↑ ⇒ bounded monotone) [PROVED IN THIS RUN; likely folklore — cf. Väänänen 1997 "bounded monotone", van Benthem 1986].**
Let Q ⊆ ℕ² be recognized through ν×ν: ℕ² → C_{t,p}×C_{t,p} (ν(x) = x for x < t+p, else t + ((x−t) mod p)), and right-MON↑. Then for n ≥ 2t+2p either f_Q(n) ≤ t or f_Q(n) ≥ n − t − p + 1; which case occurs depends only on n mod p.

*Proof.* In the zone Z = {(a,b): a ≥ t, b ≥ t+p}, set x_i = (a+i, b−i), i = 0..p. All x_i lie in {a ≥ t, b ≥ t} and x_p ≡ x_0 under ν×ν, so Q(x_p) = Q(x_0). MON↑ gives Q(x_i) ⇒ Q(x_{i+1}). If some Q(x_i) holds, then Q(x_p) = Q(x_0) holds and hence all Q(x_j). So Q is constant along anti-diagonal steps inside Z; on row n the zone segment is a ∈ [t, n−t−p], non-empty for n ≥ 2t+p, and Q is constant on it. If true, MON gives f_Q(n) ≤ t; if false, f_Q(n) > n−t−p. The value on the zone segment depends on (ν(a), ν(n−a)) for one a, hence (shifting a by p) only on n mod p. ∎

Consequence: FA-computable monotone CQE quantifiers have no interior proportion boundary (profile ρ ∈ {1_{[0,1]}, 0} per residue class) — *most* is out of reach of finite memory. [KNOWN in substance: van Benthem 1986]

**Lemma A1 (smooth ∩ Presburger ⇒ unique asymptotic proportion) [PROVED IN THIS RUN, modulo K10; likely folklore].**
Let Q be smooth (03 §1) and Presburger-definable. Then either Q has only finitely many non-empty rows, or there are α ∈ [0,1] ∩ ℚ, a period P ≥ 1, N₀ and rationals β_0..β_{P−1} with
 f_Q(n) = αn + β_{n mod P} for all n ≥ N₀ (in particular |f_Q(n) − αn| is bounded).

*Proof.* Smoothness gives (i) (a,b) ∈ Q ⇒ (a+1,b) ∈ Q, so row n non-empty ⇒ row n+1 non-empty and f(n+1) ≤ f(n)+1; (ii) (a,b) ∈ Q, b ≥ 1 ⇒ (a,b−1) ∈ Q, so f(n−1) ≤ f(n) when row n is non-empty with f(n) < n (if f(n) = n, the point (n,0) gives nothing in row n−1 but then f(n−1) ≤ n−1 < n trivially or row n−1 is empty; in all cases f is non-decreasing on the eventually non-empty rows: f(n) ≤ f(n+1) ≤ f(n)+1). f is Presburger-definable (f(n) = min{a ≤ n : Q(a, n−a)}), so by K10 it is eventually quasi-linear: f(n) = α_r n + β_r for n ≡ r (mod P), n ≥ N₀. The increments f(n+1) − f(n) = (α_{r+1} − α_r) n + const lie in {0,1} for all large n ≡ r, which forces α_{r+1} = α_r for every r. Hence a single slope α, and 0 ≤ α ≤ 1 because 0 ≤ f(n) ≤ n. (The β_r are rational, in general not integers: *most* has f(n) = ⌊n/2⌋+1, i.e. α = 1/2, β = 1 on even and 1/2 on odd n.) ∎

Corollary: with respect to any row-mixture prior, Q has density profile ρ = 1_{[α,1]} (§07). Examples: *some* (α=0, β=1), *at least k* (α=0), *all* (α=1, β=0), *all but k* (α=1, β=−k), *most* (α=1/2, f(n) = ⌊n/2⌋+1), *at least half* (f(n) = ⌈n/2⌉).

**Not achieved (A★).** We found no classification theorem that separates attested from unattested meanings *without* assuming MON/smoothness. Syntactic-monoid translations of MON (ordered monoids), permutation closure (commutative monoids) and EXT/CON (letter deletion) are [BASELINE] translations, recorded in 03 K2–K3. Route A is closed for this round as **[FAILED ROUTE: reduces to known semantic-automata theory]**, except for A1/A2 used as lemmas in §07.
