# 03 — Definitions, known results, observation models

## 1. Definitions (English, self-contained)

A *type ⟨1,1⟩ quantifier* Q assigns to each finite set M a relation Q_M ⊆ P(M)×P(M).

- **CON**: Q_M(A,B) ⇔ Q_M(A, A∩B).
- **EXT**: if A,B ⊆ M ⊆ M′ then Q_M(A,B) ⇔ Q_{M′}(A,B).
- **ISOM/QUANT**: for bijections f: M→M′, Q_M(A,B) ⇔ Q_{M′}(f[A], f[B]). (Relative to structures with only the two predicates; with order or features present, ISOM w.r.t. the richer signature is a different, weaker condition.)
- Under ISOM, Q is a function of (a,b,c,d) = (|A∩B|,|A\B|,|B\A|,|M\(A∪B)|). Under CON+ISOM+EXT ("CQE"), Q is a function of (a,b) — the **number triangle** representation; write Q ⊆ ℕ² and n = a+b = |A|. [KNOWN: van Benthem 1986; Westerståhl 1984]
- **Right MON↑**: B ⊆ B′, Q(A,B) ⇒ Q(A,B′). For CQE: (a,b) ∈ Q, b ≥ 1 ⇒ (a+1,b−1) ∈ Q. Threshold function f_Q(n) = min{a : (a,n−a) ∈ Q} (∞ if none); Q right-MON↑ iff each row is a final segment.
- **CONV** (right): B ⊆ B′ ⊆ B″, Q(A,B), Q(A,B″) ⇒ Q(A,B′). CQE: each row is an interval.
- **Persistence (left MON↑, "PER")**: A ⊆ A′ ⇒ (Q(A,B) ⇒ Q(A′,B)). CQE: Q is an up-set of (ℕ², ≤×≤).
- **Smoothness** (Peters–Westerståhl): CQE, (a,b) ∈ Q ⇒ (a+1,b) ∈ Q and (a,b) ∈ Q, b ≥ 1 ⇒ (a,b−1) ∈ Q (we use this "↑SE + ↓NW" form; equivalently Q is an up-set of the order (a,b) ⪯ (a′,b′) :⇔ a ≤ a′ ∧ b ≥ b′). Smooth ⇒ right MON↑.
- **Oscillation** (Väänänen 1997): sw_n(Q) = #{a < n : Q(a,n−a) ≠ Q(a+1,n−a−1)}. Q is *boundedly oscillating* if sup_n sw_n(Q) < ∞. MON ⇔ sw_n ≤ 1 with the right orientation; CONV ⇔ pattern 0*1*0* (sw_n ≤ 2).

## 2. Observation levels (fixed for all theorems)

| Level | Learner receives | Used in |
|---|---|---|
| S0 | utterances only | not used (no claim made) |
| S1⁺ | **text**: an enumeration of scenes in which "Det A B" is true (positive data), roles A/B given by syntax | §05 Thm B1 |
| S2 | i.i.d. or adversarial labelled scenes (scene, truth value) | §05 Thm B2, §07 |
| S2[≤N] | S2 restricted to scenes with \|A\| ≤ N (or \|M\| ≤ N) | §05 Thm B2 |
| S2-W | S2 where the scene is perceived through Weber-noisy numerosity (§07) | §07 |
| S3 | membership/equivalence queries | only as baseline (Clark 1996: FO GQs MAT-learnable [SECONDARY]) |
| S4 | full truth table / oracle | only as control |

Raw-scene vs reduced representation is a separate axis; it is stated per result.

## 3. Known results used as baselines (not claimed)

K1 [KNOWN] CQE ⇔ number-triangle representation.
K2 [KNOWN, van Benthem 1986] CQE Q is FO-definable ⇔ its language over {1 = A∩B, 0 = A\B} is accepted by a permutation-closed acyclic DFA; FA-recognizable ⇔ (Mostowski 1998) FO + divisibility; PDA-recognizable ⇔ Presburger-definable (for type ⟨1,1⟩ CQE).
K3 [KNOWN, Mezei's theorem] A subset of ℕ² is recognizable (by a finite monoid via ℕ²→M) ⇔ finite union of X×Y with X,Y ultimately periodic. Commutative regular CQE quantifiers ⇔ recognizable subsets of ℕ².
K4 [KNOWN, Väänänen 1997 Thm 8] Q definable in FO(monotone quantifiers) ⇔ boundedly oscillating. ⇒ *even* is not definable from monotone quantifiers at all.
K5 [KNOWN] Boolean operations preserve CON; negation flips MON direction; conjunction of ↑ and ↓ gives CONV; *exactly k* = at least k ∧ at most k.
K6 [KNOWN, Gold 1967] In S2 (informant) every r.e. class with uniformly decidable membership is identifiable in the limit; hence S2 identifiability never distinguishes universals — only rates/priors can.
K7 [KNOWN, Angluin 1980] Text-identifiability of an indexed family ⇔ every member has a finite tell-tale.
K8 [KNOWN, Tiede 1999 via secondary] Persistent quantifiers are text-identifiable.
K9 [KNOWN, two-point method] If Q, Q′ agree on supp(P), no learner distinguishes them under P.
K10 [KNOWN, Presburger] Every Presburger-definable function ℕ→ℕ is eventually quasi-linear: ∃p, N₀ and rationals α_r, integers-valued affine pieces such that for n ≥ N₀, n ≡ r (mod p): f(n) = α_r n + β_r (with α_r p ∈ ℤ). (Standard consequence of quantifier elimination / semilinearity of graphs.)

## 4. Information-accounting rule

Ω_2 hard-codes CON+QUANT+EXT; any learnability comparison run on Ω_2 says nothing about those three universals. All CON comparisons in this round are run on Ω_4 or Ω_raw. Order-sensitive meanings live only in Ω_raw.
