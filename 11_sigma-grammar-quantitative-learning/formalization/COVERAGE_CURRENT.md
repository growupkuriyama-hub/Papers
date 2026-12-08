# Current statement coverage

Manuscript baseline: [PR #287, main `f034aa5e`](https://github.com/growupkuriyama-hub/Papers/commit/f034aa5e828c91122ca47315c7f9237893bc7b8e).
The English main file has Git blob `a8527b132c2e248b1f93ea7b111bc7ddd4e7b9ae`;
the [source inventory](checkpoints/fixed-typing-sources.txt) pins the included sections.

**6/23 proof-bearing numbered results** are checked on their recorded
models/interfaces in the current manuscript. Definitions, examples, the
unnumbered summary theorem and partial proofs are not counted. The former
rank-zero DAG proposition is no longer an active statement. Its verification
is retained; it is still part of the historical **7/30** count
[at PR #277](https://github.com/growupkuriyama-hub/Papers/blob/a681494036e16a498bb12d54bb0495ea099ab830/11_sigma-grammar-quantitative-learning/formalization/COVERAGE_CURRENT.md).
See [earlier coverage](COVERAGE.md) for the original interfaces.

| Result | Manuscript label | Status |
|---|---|---|
| Theorem 2.2 | `thm:shorten` | NOT CHECKED |
| Lemma 3.2 | `lem:distcong` | CHECKED — `P11.distribution_congruence` |
| Proposition 3.4 | `prop:sound` | CHECKED — `P11.reconstruction_sound_mono` |
| Theorem 3.5 | `thm:charsample` | CHECKED with finite decomposition covers — `P11.Grammar.characteristic_bound_original` |
| Proposition 3.7 | `prop:text-learner` | CHECKED with executable covers — `P11.CoverFamily.ExecutableCovers.textLearner_min_cost` |
| Lemma 3.8 | `lem:output-fibre` | CHECKED — `P11.output_fibre_exclusion` |
| Proposition 3.9 | `prop:exp-ceiling` | NOT CHECKED |
| Proposition 4.2 | `prop:lift-minimal` | CHECKED — `terminal_lift_factor`, `terminal_lift_thickness` |
| Proposition 4.3 | `prop:poly-updates` | PARTIAL — application enumeration and chart bounds; full update time open |
| Lemma 4.4 | `lem:pattern` | NOT CHECKED |
| Proposition 4.5 | `prop:pair-graph` | NOT CHECKED |
| Lemma 4.6 | `lem:long-products` | NOT CHECKED |
| Lemma 4.7 | `lem:lift-path` | NOT CHECKED |
| Theorem 4.8 | `thm:dichotomy` | NOT CHECKED |
| Proposition 5.1 | `prop:unary-equivalence` | NOT CHECKED |
| Lemma 6.1 | `lem:word` | NOT CHECKED |
| Theorem 6.2 | `thm:fibre-lower` | NOT CHECKED |
| Theorem 7.1 | `thm:fibre-upper` | PARTIAL — common powers, comparable idempotents, rectangular-group extension, nilpotent-quotient prefix bound and group-prefix splice |
| Lemma 7.2 | `lem:fibre-sentinels` | NOT CHECKED |
| Corollary 7.3 | `cor:fibre-isolated` | NOT CHECKED |
| Proposition 7.4 | `prop:fibre-test` | NOT CHECKED |
| Theorem 8.1 | `thm:extension` | NOT CHECKED |
| Proposition A.1 | `prop:minimum-reduction` | NOT CHECKED |

## New fixed-typing checkpoint

- `P11.FixedTyping.commute_iff_common_power`: a pair of literal free
  words commutes exactly when it consists of powers of a common word.
  The empty word is allowed in this lemma, and is excluded explicitly
  by `PosWord` when evaluating a typing. This lemma does not yet package
  a primitive root or the single-root theorem for a whole fibre.
- `P11.FixedTyping.idempotent_eq_of_absorption`: for a surjective typing
  from positive words to a semigroup, if the fibre over the idempotent
  (f) is commutative and (fe=f) for an idempotent (e), then (f=e).
  The proof cancels literal words only. It does not cancel in the target
  semigroup or assume that it has a unit.
- `P11.FixedTyping.RectangularIdeal.existsUnique_extend`: the group
  coordinate extends uniquely from any nonempty two-sided rectangular-group
  ideal to a semigroup homomorphism. The proof uses a single sandwich anchor
  and gives the coordinate-extending map used in the algebraic reduction.
- `P11.FixedTyping.prod_eq_zero_of_long_nilpotent`: in a finite monoid with
  zero, the nonempty-prefix collision bounds the length of nonzero products
  from a multiplicatively closed family of elements with a zero power.
  The construction of the local quotient and the reduction of interleaved
  factors to quotient blocks are not yet formalized.
- `P11.FixedTyping.exists_prefixSplice_preserving_product`: for a finite
  group, sufficiently many aligned original/alternative multipliers guarantee
  a nonempty replacement interval preserving the overall product. The group
  need not be abelian. This is the algebraic replacement step of §7.2,
  not yet its marked grammar or transducer correctness argument.
- Next: construct the local quotient and prove the threshold for interleaved
  factors, or connect the splice to the marked grammar product of §7.2.
  Theorem 7.1 is still partial. The native lower bound, representative
  length theorem, and full expanded-time bound are not claimed.
