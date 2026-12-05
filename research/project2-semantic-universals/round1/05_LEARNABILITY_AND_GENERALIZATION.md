# 05 — Learnability and generalization (Route B): three dissociation results

## 日本語要約
学習可能性で普遍性を説明する路線について、**どのデータ体制でも普遍性が単独では出てこない**ことを三つの命題で示した（いずれも証明は初等的で、強さは「切り分け」にある）。
- B1（正例のみ S1⁺）：Gold の意味で正例から同定可能なのは**持続性（左上向き単調）**クラスで、これは普遍性ではなく（all/no/most が違反）非凸な意味も含む。右単調クラスも滑らかクラスも、有限変更で閉じていれば**正例から同定不可能**（most や some でさえ tell-tale を持たない）。
- B2（小集合だけの S2[≤N]）：未知サイズへの外挿保証を決めるのは有限モノイドの大きさ (t,p) で、単調性ではない（偶数は 2 で十分、at least 25 は 25 必要）。
- B3（役割交換対称性）：A/B の役割を交換する対称性をもつ場面分布と学習器では、not all と not only の学習曲線は**厳密に一致**する。保存性の学習優位は、役割の非対称（限定詞の統語枠・場面分布）からしか生じ得ない。Knowlton らの「動詞枠では差が消える」結果と整合。

## B1 — Text learnability does not track the universals [PROVED IN THIS RUN; ingredients KNOWN]

Level S1⁺, layer Ω₂ (CQE assumed; this only weakens the negative parts). Identification in the limit from text (Gold); K7 (Angluin) is used in its "no tell-tale ⇒ not identifiable" direction, which holds for arbitrary classes.

**(i)** The class PER of *all* persistent CQE quantifiers (up-sets of (ℕ², ≤×≤)) is identifiable from text by the learner "output the up-closure of the data". *Proof.* Dickson's lemma: every up-set U has a finite set of minimal elements B(U), and U = ↑B(U). The learner's hypothesis is always ⊆ U and equals U once B(U) has appeared. ∎ [KNOWN in substance: Tiede 1999 via secondary sources]
PER contains non-convex members, e.g. {a ≥ 2 or b ≥ 2} (row 2 = T F T), and excludes *all, no, most, at most k*.

**(ii)** Let 𝓜 be a class of right-MON↑ CQE quantifiers closed under deleting a single point that is the minimum of its row (a "single-row raise"). If Q ∈ 𝓜 has infinitely many non-empty rows, Q has no tell-tale in 𝓜; hence 𝓜 is not text-identifiable. *Proof.* Given finite T ⊆ Q, pick a non-empty row n₀ beyond all rows met by T and delete (f_Q(n₀), n₀ − f_Q(n₀)); the result Q′ ∈ 𝓜 satisfies T ⊆ Q′ ⊊ Q. ∎
Closure holds for: all right-MON↑; right-MON↑ ∩ FA-recognizable; right-MON↑ ∩ Presburger; right-MON↑ ∩ FO (finite modifications preserve each).

**(iii)** Smooth classes. Let 𝓢 be a class of smooth CQE quantifiers closed under deleting a ⪯-minimal element and under "cutting a column tail" Q ↦ Q \ {(k, b) : b ≥ b₀} whenever the result is smooth. Then *most* (if in 𝓢) and *some* (if in 𝓢) have no tell-tale. *Proof.* *most*: its ⪯-minimal elements are (m+1, m), m ≥ 0 — infinitely many; removing a minimal element of an up-set leaves an up-set; choose one beyond T. *some*: Q′ = {a ≥ 2} ∪ {(1,b) : b < b₀} is smooth (checked directly: (1,b) with b < b₀ goes to (2,b) and (1,b−1)), Q′ ⊊ *some*, and contains any finite T once b₀ exceeds T's b-values. ∎ Smooth ∩ FO and smooth ∩ Presburger satisfy both closures (finite / definable modifications).
E4 (10) re-checks the three constructions on truncations: 200/200 each.

**Reading.** In the only regime where Gold-style learnability discriminates classes at all (positive data; with informant data K6 makes everything recursive identifiable), it favours *persistence*, which is not a semantic universal and admits non-convex meanings, and it disfavours exactly the scope-monotone and smooth classes that the universals describe. So "learnability from positive data" cannot be the explanation of MON — a negative result that, as far as we found, is not stated in Tiede (1999) [secondary], Gierasimczuk (2009) or the 2026 survey (which does not treat Gold learning).

## B2 — Extrapolation from small sets is governed by monoid size, not by universals [PROVED IN THIS RUN; elementary]

Level S2[≤N], layer Ω₂.
**(i) No-go.** For every CQE Q, every N, and each of the classes right-MON↑, right-MON↓, CONV, smooth, PER (each intersected with FO or Presburger), there is Q′ ≠ Q in the same class(es) as Q that agrees with Q on all scenes with |A| ≤ N. *Proof.* Modify Q on one row n > N inside the class (raise/lower one threshold, or for PER add the up-closure of one point of size > N, which only adds points of size > N). ∎ [two-point method, KNOWN]
**(ii) Positive.** If Q, Q′ are both recognized through ν×ν into C_{t,p}×C_{t,p} and agree on all (a,b) with a+b ≤ 2(t+p) − 2, then Q = Q′; the bound is tight. *Proof.* Membership depends only on (ν(a), ν(b)) and every class has a representative in [0, t+p)², of size ≤ 2(t+p)−2; two quantifiers differing only on the class of (t+p−1, t+p−1) first differ at size 2(t+p)−2. ∎ E3 confirms by brute force for (t,p) ∈ {(0,1),(1,1),(0,2),(1,2),(2,1)}.
**(iii) Dissociation.** *even* vs *odd*: horizon 0 (they differ at size 0). *at least 25* vs *at least 26* (both MON, FO): first difference at size 25. Monotonicity buys no extrapolation guarantee; small (t,p) does, and parity has the smallest.

## B3 — Converse symmetry: conservativity cannot come from the truth function alone [PROVED IN THIS RUN; trivial equivariance]

Level S2, layer Ω₄ or Ω_raw (CON **not** assumed). Let τ swap the roles of the two predicates: τ(M,A,B) = (M,B,A), and Q^τ(A,B) := Q(B,A). Note *only*(A,B) = *all*(B,A), so *not only* = (*not all*)^τ.

**Proposition.** If the scene distribution 𝒟 is τ-invariant and the learner L is τ-equivariant (L(τ·data) = τ·L(data), e.g. a Bayesian learner with a τ-invariant prior over a τ-closed hypothesis class), then for every k and every loss that is τ-invariant, the expected loss after k samples is the same for target Q and target Q^τ.
*Proof.* The map (sample sequence, test scene) ↦ τ(·) pushes the k-sample experiment for Q^τ onto the experiment for Q and preserves 𝒟^{⊗(k+1)}; equivariance carries predictions along. ∎
**Consequence.** Any learning advantage of *not all* over *not only* must come from a role asymmetry — in the data (which scenes occur, which set is small or attended) or in the learner (the determiner frame marks A as restrictor). It cannot be an intrinsic simplicity of the conservative truth function. This aligns with Knowlton, Trueswell & Papafragou (Exp 4: no difference when *gleeb* is a verb) and with interface/structural accounts (Romoli; restricted quantification), and against a purely learnability-based explanation of CON. E5: symmetric prior → identical curves within MC error; our reconstruction of the 2026 CON-item distribution (asymmetric) → the ideal learner is better on *not only* for k ≤ 3 (base-rate effect) and better on *not all* from k ≈ 5 on (k = 8: 0.973 vs 0.946; see 10). The reconstruction is ours; the actual generator is not published in what we read.

## What B does *not* deliver (B★)

No uniform theorem was found in which independently motivated observation + bias yield MON (or CON) as a consequence. B1–B3 are **necessity/dissociation** results: they identify that (a) a numerical-order prior and (b) a uniformity prior (small observation monoid / description length) are both indispensable for any learnability account of MON, and that (c) a role asymmetry is indispensable for any learnability account of CON. These are the "necessary-factor" questions that Steinert-Threlkeld & Szymanik (2026) list as open; our answers are elementary.
