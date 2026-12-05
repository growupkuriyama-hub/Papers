# 09 — Pre-registration of computational experiments (committed before any code was run)

Committed: 2026-12-05, before `code/` contained any experiment script. Anything changed after the first run is marked **[EXPLORATORY]** in 10.

General: Python 3.13, numpy/scipy only (versions logged by the scripts), seeds fixed (20261205 + k), exact enumeration where feasible, Monte Carlo only where stated with N_MC and standard errors reported.

## E1 — Enumeration of row patterns (Ω₂, CQE layer; says nothing about CON/QUANT/EXT)
For n = 0..14: number of rows (truth vectors over a = 0..n) that are right-MON↑, right-MON↓, CONV (0*1*0*), non-convex; distribution of sw_n. Constants included and excluded separately; n = 0 row has 2 patterns (reported). Purpose: baseline counts only — **not** a learnability theory.

## E2 — Weber-noise verification (S2-W)
Model W(σ, s): a count k ≤ s is perceived exactly (subitizing range s ∈ {0, 4}); k = 0 is always perceived exactly ("none present"); a count k > s is perceived as log k̂ = log k + σZ, Z ~ N(0,1), independently for the two counts a = |A∩B| and b = |A\B| (CQE layer) — in E5 also for c = |B\A|. The verifier is the Bayes-optimal rule given the scene prior. σ ∈ {0.10, 0.15, 0.20, 0.30}.

Scene priors: (P-small) n uniform on 1..8, a uniform on 0..n (2026-like, one shape type); (P-large) n uniform on 20..40, a uniform on 0..n.

Quantifiers (CQE, defined on (a,b), n = a+b):
some (a≥1), all (b=0), no (a=0), not-all (b≥1), at-least-3, at-most-2, between-3-and-6, even (a even), most (a>b), at-least-half (2a≥n), edge (10a<n or 10a>9n), center (2n ≤ 5a ≤ 3n i.e. 40–60%), third (3a ≥ n), two-thirds (3a ≥ 2n).

Pre-registered predictions (from the analytic results to be proved in 07; stated now):
- **H1** (oscillation law): under P-large, Bayes accuracy of *even* ≤ 0.5 + 0.05 for all σ ≥ 0.10 and s ≤ 4.
- **H2** (boundary law): under the continuum limit (p uniform on (0,1), observation logit p + N(0, 2σ²)), the Bayes error of a profile with boundaries p_i equals (2σ/√π)·Σ p_i(1−p_i) + o(σ); numerically the relative deviation at σ = 0.05 is < 15% for most, third, center, edge.
- **H3** (dissociation, primary): under P-large, accuracy(edge) > accuracy(center) for every σ in the grid. Under the same DSL, MDL(edge) ≥ MDL(center) (E6), i.e. MDL and convexity predict the opposite ordering or a tie.
- **H4** (descriptive only, n.s. expected): under P-small with s ∈ {0,4}, rank order of {at-least-3, at-most-2, between-3-6, even} by Weber accuracy; Spearman ρ with the reported 2026 test accuracies (81, 67, 67, 58.2) reported without significance claims (4 points).

## E3 — Extrapolation horizon (S2[≤N], Ω₂)
For recognizable Q ⊆ ℕ² whose syntactic image lies in C_{t,p} × C_{t,p} (C_{t,p} = cyclic monoid with index t, period p), brute-force all such Q for (t,p) ∈ {(0,1),(1,1),(0,2),(1,2),(2,1)}: (i) agreement on the box [0, t+p)² implies agreement on [0,40)²; (ii) minimal N such that agreement on all (a,b) with a+b ≤ N implies agreement on [0,40)² over the whole class; compare with bound 2(t+p)−2. Plus explicit monotone pairs with arbitrarily large horizon.

## E4 — Text (positive-data) sanity checks
Finite truncations (rows n ≤ 30) of the constructions in Thm B1: (i) for random finite T ⊆ most, construct smooth Presburger Q′ with T ⊆ Q′ ⊊ most and verify smoothness on the truncation; (ii) Dickson-basis tell-tales for random persistent sets.

## E5 — Converse symmetry for CON (Ω₄ layer, S2)
Learner: Bayesian with uniform prior over a fixed hypothesis family H₄ of 1- and 2-literal Boolean formulas over atoms {x ≥ 1, x = 0, x ≥ y : x,y ∈ {a,b,c}} (H₄ is closed under the role swap b ↔ c). Targets: not-all (b ≥ 1), not-only (c ≥ 1). Scene priors: (σ-symmetric) a,b,c iid uniform 0..4; (2026-CON-like) two shape types ≤ 4 each and at least one A∩B element present (our reconstruction of the reported constraint; exact generator unknown). Metric: posterior-predictive accuracy after k = 1..20 samples (N_MC = 4000). Prediction **H5**: identical curves (up to MC error) under the symmetric prior; a difference may appear only under an asymmetric prior. (This illustrates a trivial equivariance theorem; it is not evidence about humans.)

## E6 — Description length in a fixed DSL (our DSL, not van de Pol et al.'s grammar)
Primitives: a, b, n (=a+b), integer constants 0..10, +, ×-by-constant, ≥, =, mod-2, ¬, ∧, ∨. Size = number of nodes. Exhaustive search up to size 11 over expressions; minimal size per target in E2's list (or "> 11"). Report alongside E2 accuracies; **primary use: H3's MDL clause** and a table of where MDL and Weber accuracy disagree.

## Stopping rules
All enumerations are exact and finite; Monte Carlo sizes fixed above; no hyper-parameter tuning against the 2026 numbers.
