# 08 — Counterexamples and adversarial checks (brief §6 table, answered)

| Control | Claim tested | Result in this run |
|---|---|---|
| parity / *even* | "finite-state easy ⇒ natural / monotone" | **[COUNTEREXAMPLE]** to automata-complexity accounts: 2-state, DSL size 2 (E6), yet asymptotic Weber error 1/2 (W2, E2b: 0.506 at n∈[200,400]). Also not definable from monotone quantifiers (Väänänen, KNOWN). |
| *most* vs *at least k* | same CON/MON, different resources | *most* non-regular (A2 ⇒ no FA-computable interior boundary); Weber cost 0.25 vs 0 (C5). |
| *exactly k*, *between k,l* | MON vs CONV; lexical vs compositional | *between 3 and 6* is CONV, sw ≤ 2; under Weber/subitizing s = 4 it is the only small-set condition below ceiling except *even* (E2 P-small). Lexicalization question left open (06). |
| *only*, reverse-proportional *many* | true CON counterexample or category issue? | B3: for *only*/*not only* the learnability difference must come from role asymmetry; we take no position on the category of *only*. Westerståhl-*many* not modelled. |
| *first k*, *last k* | QUANT excluded by the hypothesis space? | Not representable in Ω₂/W model; explicitly outside §07. Ramotowska et al.: QUANT effect not robust after strategy control. |
| cheap override (agree up to N, flip beyond) | finite identification to all sizes | B2(i): exists inside every universal-defined class, including FO/Presburger members; MON gives no protection. |
| giving the correct A/B structure | circularity | All CON statements are in Ω₄ (B3, E5). §07 explicitly **assumes** CON+QUANT via the observation and claims nothing about them. |
| DSL changes | description length depends on primitives | With the *mod 2* primitive *even* has size 2 (E6); without it *even* is not expressible at any size (a quantifier-free Boolean combination of linear (in)equalities restricted to the line b = 0 is a finite union of intervals; parity is not). MDL rankings are primitive-dependent (06.3). [argument, not a run] |
| non-universal meanings useful in the environment | overgeneralization from distribution | E5: under our reconstruction of the 2026 CON item distribution, the base rate alone favours *not only* for the first 3 examples. W3: boundary costs scale with the scene density g(p); a world rich in balanced scenes penalizes *most* more. |
| monotone but not Weber-robust | MON ⇒ naturalness under ANS | **[COUNTEREXAMPLE]** Q_alt (C2(ii)): MON, Presburger, sw ≤ 1, error → 1/6 for every σ (E2c: 0.166 at N=200). |
| unboundedly oscillating but Weber-robust | oscillation ⇒ unnatural under ANS | **[COUNTEREXAMPLE]** "a not a perfect square": ρ ≡ 1, error → 0. |
| convex vs non-convex under ANS | Weber ⇒ convexity | **[COUNTEREXAMPLE]** edge (non-convex) beats center (convex) and *most* (monotone): C3, E2. |

Finite checks vs proofs: every row marked [COUNTEREXAMPLE] above is either an exact construction (proved in 05/07) or a theorem-backed numerical illustration; no finite computation was promoted to an all-n theorem.
