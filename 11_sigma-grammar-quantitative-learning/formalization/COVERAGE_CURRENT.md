# Current statement coverage: word-only manuscript

Baseline: [main ef1b731](https://github.com/growupkuriyama-hub/Papers/commit/ef1b731257bb9bdb37cd103b7308ef0afa2b5b9f).
The [recursive source inventory](checkpoints/word-only-sources-2026-12-12.txt)
pins the active English TeX (the baseline commit also contains the two PDFs).
This edition uses **transient** for a type outside the minimal ideal.
Result C here concerns **word typings**; it is not the archived result C
about tree signatures.

**5 of 17 proof-bearing numbered results** are checked on the stated
interfaces. A partial entry, a definition, or a result from an earlier
tree manuscript does not count as checked. See the
[nullable and word-reconstruction checkpoint](checkpoints/nullable-word-2026-12-12.md) and the
[diagnostic checkpoint](checkpoints/word-diagnostics-2026-12-12.md).

| Result | Manuscript label | Status |
|---|---|---|
| Lemma 2.2 | `lem:transient` | CHECKED: all four equivalent conditions and the no-return assertion, in `MinimalIdeal.transient_idempotent`. A group corner means that every element of the corner monoid is a unit. |
| Lemma 2.5 | `lem:contract` | NOT CHECKED on its exact interface; analogous height and no-repeat results are used by the positive CFG upper bound. |
| Lemma 2.6 | `lem:augment` | NOT CHECKED as a separate statement on this interface; literal-extension preservation is used inside the positive CFG proof. |
| Proposition 3.2 | `prop:sound` | CHECKED: `DirectWordRec.word_soundness_and_coverage` for the current word-factor CFG and the fresh-identity extension; label finiteness and monotonicity are also checked. This is not an executable reconstruction or time bound. |
| Theorem 3.3 | `thm:charsample` | PARTIAL: the earlier construction is checked in the general signature model; the direct word operator and the new parent-rule witness reuse are not certified. |
| Proposition 3.4 | `prop:text-learner` | PARTIAL: earlier convergence and chart interfaces, not the exact word operator with the cheapest-repeat bound and update time together. |
| Lemma 3.5 | `lem:output-fibre` | PARTIAL: the two evidence exclusions in the general filtered class, not their complete concrete word CFG bridge. |
| Lemma 4.1 | `lem:word` | NOT CHECKED: exact partial pushdown action. |
| Theorem 4.2 (A) | `thm:fibre-lower` | NOT CHECKED: fixed-alphabet synchronization and necessary long word. |
| Lemma 5.1 | `lem:algebraic` | CHECKED: `FibreCondition.idempotent_unique` and `FibreCondition.local_product_mem_minimal`, including the threshold `|S|+1` for an arbitrary local product. |
| Theorem 5.2 (B) | `thm:fibre-upper` | PARTIAL: the (F) representative bound now includes all four binary rule forms, including empty rules and empty yields, via `NullableBinaryCFG.polynomial_representatives`. The conversion computes nullability, preserves positive yields at every label, and accounts for the rule-plus-right-hand-side size and ordinary thickness. Binarization of arbitrary right-hand sides, the exact improved degree, the full evidence-cost transfer, and necessity are not checked. |
| Lemma 5.3 | `lem:fibre-sentinels` | CHECKED: `BinaryCFG.many_sentinels` and its uniform finite-type parameters. The proof does not require the type map to be onto. |
| Proposition 5.4 | `prop:minimum-reduction` | CHECKED: `BinaryCFG.LiteralExtension.minimum_reduction` via intrinsic minimal-ideal stability rather than Rees coordinates. |
| Corollary 6.1 (C, semigroup side) | `cor:semigroup-level` | PARTIAL: `localGroup_iff_every_finite_typing` and the `|S|+1` alphabet construction establish the algebraic equivalence with universal (F). Transfer to evidence relies on the still-partial Theorem 5.2. |
| Proposition 6.2 (C, table input) | `prop:fibre-test` | NOT CHECKED: the multiplication-table algorithm and the linear-length negative-certificate bound. |
| Proposition 6.3 (C, transition input) | `prop:fibre-automaton` | PARTIAL: exact equivalence of failure of (F), the two-return-word test, and internal labelled branching in a mergeable pair component. The \(O(|\mathcal Q|^2|\Sigma|)\) algorithm and `NL`-completeness are not certified. |
| Corollary 7.1 | `cor:tcs1-operator` | NOT CHECKED: optional transfer to the companion operator. |

Earlier reports and the proof modules for previous editions remain
available. In particular, see the
[2026-12-11 run-cover checkpoint](checkpoints/outside-run-cover-2026-12-11.md)
for the unconditional representative bound, and
[historical coverage](COVERAGE.md) for the tree editions.
