# 10 — Experiment results (against the pre-registration in 09)

Environment: Python 3.13.18, numpy 2.5.3, scipy 1.18.1, 2 CPUs. Seeds as in scripts. Raw outputs: `results/*.json`.

## E1 (row-pattern counts) — baseline only
Rows over a = 0..n: #right-MON↑ = n+2 (incl. 2 constants), #CONV = 1 + (n+1)(n+2)/2, all = 2^{n+1}. n = 8: 10 / 46 / 512; n = 14: 16 / 121 / 32768. Fixed-n VC dimensions [KNOWN]: thresholds 1, intervals 2, arbitrary rows n+1. Status: as pre-registered; no theoretical weight.

## E2 (Weber verification)
Bayes accuracy (selected; full table in results/e2_results.json):

| | at-least-3 | at-most-2 | between-3-6 | even | most | third | edge | center |
|---|---|---|---|---|---|---|---|---|
| P-small, s=0, σ=.15 | .975 | .975 | .953 | .855 | .982 | .984 | 1.000 | .965 |
| P-small, s=4, σ=.15 | 1.000 | 1.000 | .979 | .952 | 1.000 | 1.000 | 1.000 | 1.000 |
| P-large, s=0, σ=.15 | .994 | .994 | .970 | .565 | .960 | .965 | .975 | .923 |
| P-large, s=4, σ=.15 | 1.000 | 1.000 | .976 | .598 | .960 | .965 | .986 | .923 |

- **H1 — NOT MET as pre-registered.** Under P-large (n ≤ 40) *even* reached 0.538–0.609 (threshold was ≤ 0.55 for all σ, s). Finite-size effect near the edges/subitizing range. [EXPLORATORY] E2b (n uniform on [N,2N]): 0.634 (N=10) → 0.565 → 0.526 → 0.513 → 0.506 (N=200), s = 0, σ = .15 — consistent with W2's limit 1/2, but H1's finite-n threshold was wrong.
- **H2 — MET.** Continuum Bayes error vs boundary law: relative deviation 0.01%–1.4% for σ ∈ {.02,.05,.10,.20} (most, third, center, edge).
- **H3 — Weber clause MET, MDL clause NOT MET.** edge > center for every σ under P-large (e.g. .975 vs .923 at σ = .15). But in our DSL MDL(edge) = 12 < MDL(center) ≥ 14 (exhaustive to size 13; sizes 14–15 partially pruned) — MDL ranks the pair the same way as Weber. **The edge/center pair therefore does not discriminate Weber from MDL.** The discriminating contrasts are instead *even* (MDL 2, the simplest non-trivial target; Weber worst) and boundary location among single-boundary proportional quantifiers (11).
- **H4 (descriptive).** Weber order at-least-3 = at-most-2 > between > even for all σ and s ∈ {0,4}; Spearman ρ = 0.833 with the reported 2026 accuracies (81, 67, 67, 58.2); 4 points, no inference. Mismatch: Weber predicts no ↑/↓ difference (observed β = 0.85).
- [EXPLORATORY] E2c: Q_alt (MON, Presburger) full-observer error 0.156 → 0.166 (N = 20 → 200), ratio-continuum 0.1667 for σ ∈ {.15,.05,.01}: confirms C2(ii).

## E3 (extrapolation horizon) — MET
Brute force over all quantifiers recognized through C_{t,p}² for (t,p) ∈ {(0,1),(1,1),(0,2),(1,2),(2,1)}: distinct on the box ⇒ distinct (all cases); worst first-difference size = 2(t+p) − 2 exactly (0,2,2,4,4). Monotone subclasses: worst 0,2,1,3,4. Explicit: *at least 25* vs *at least 26* first differ at size 25; *even* vs *odd* at size 0.

## E4 (text tell-tales) — MET after a harness fix
First run reported 91/200 and 172/200 because sampled T sometimes touched the last truncated row (no fresh row available) — a test-harness artefact, not a counterexample. [Harness fix after first run] sample T from rows ≤ 20: 200/200 for all three constructions (most, persistent basis learner, *some* in the smooth class).

## E5 (converse symmetry) — MET after a bug fix
First run showed a spurious asymmetry under the symmetric prior (0.468 vs 0.564 at k = 0): float rounding at exact ties w·h = 1/2 broke the τ-symmetry of tie-breaking. [Bug fix after first run] exact integer majority vote. Rerun (N_MC = 2000; pre-registration said 4000 — reduced for time, recorded here): symmetric prior: not-all vs not-only 0.814/0.808 (k=0), 0.929/0.928 (k=8), 0.976/0.978 (k=20) — equal within MC/test-set error (~0.01). 2026-like asymmetric prior (our reconstruction): 0.473/0.814 (k=0), 0.973/0.946 (k=8), 1.000/0.993 (k=20).

## E6 (DSL description length) — completed with pruning
Minimal sizes on the domain a+b ≤ 24: some 3, all 3, no 3, not-all 3, at-least-3 3, at-most-2 3, between-3-6 7, **even 2**, most 4, at-least-half 3, third 5, two-thirds 5, edge 12, center > 13 (exhaustive to 13; and/or products at sizes 14–15 partly skipped, so ">15 (or pruned)" in the JSON means "not found ≤ 15 under pruning"). Runtime ≈ 20 min.

## Deviations from 09 (all listed)
1. H1 threshold failed; asymptotic check E2b added (exploratory).
2. E2c added (exploratory) for C2(ii).
3. E4 harness fix; E5 tie-breaking bug fix and N_MC 4000 → 2000.
4. E6 and/or products pruned at sizes 14–15 (combinatorial cap 4·10⁶ pairs).
