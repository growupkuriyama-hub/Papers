# Resuming the word-only formalization against the December 12 manuscript

Scope: Paper 11 main at ef1b731257bb9bdb37cd103b7308ef0afa2b5b9f.
See the [source inventory](word-only-sources-2026-12-12.txt).
Neither manuscript nor either PDF was edited.

## Checked in this pass

- **Lemma 2.2.** In `P11/TransientIdempotent.lean`, a positive
  idempotent power of a sandwiched ideal element gives the lower
  idempotent in the minimal ideal. The prior all-units corner theorem
  gives the group equivalence. If a proper lower idempotent returned
  to the upper one by multiplication on either side, sandwiching
  would make it a unit of the finite corner, a contradiction.
  The assertion uses `WithOne S` on both sides, so it includes
  empty left and right extensions.
- **Lemma 5.1.** `P11/TransientFibreCondition.lean` proves uniqueness
  of the transient lower idempotent under (F). It packs arbitrary
  local products into unit gaps and individual nonunit factors,
  keeps the final gap, and proves that packing preserves the ordered
  product and the number of nonunits. This connects the exact
  \( |S|+1 \) threshold to the existing local product theorem.
- **Corollary 6.1, algebraic part.** `P11/SemigroupLevelBoundary.lean`
  extends any letter assignment to positive words. It constructs
  an onto typing failing (F) on every alphabet of size at least
  `|S|+1` for any semigroup with a transient idempotent, and proves
  the equivalence of universal (F) with the local-group condition.
  This does not bypass the learning theorem needed to replace
  universal (F) by universal polynomial evidence.
- **Proposition 6.3, witness criterion.**
  `P11/LabelledPairBranch.lean` connects distinct equal-length
  return words to internal branching in an SCC using path semantics.
  `P11/TransformationFibre.lean` proves the action/word bridge:
  a proper lower idempotent identifies distinct image states, and a
  corner unit cannot do so. `P11/PairReturnCollision.lean` proves
  the other implication by encoding finite binary sequences as
  literal equal-length return words, forcing a collision in the
  type semigroup. Taking a common positive idempotent power leaves
  the two words distinct and keeps the pair fixed. Combining the
  two implications and the graph lemma gives the exact predicate
  equivalence, not an algorithm or a complexity class.
- The smoke module instantiates an actual two-state action and a
  three-letter alphabet: two differently named identity loops at
  the pair and a letter that sends the pair to the diagonal. It runs
  the implications through the proof of failure of (F), not just a
  numerical model or an assumed witness. It also checks the no-return
  clause and the size-triggered non-(F) typing construction.

## Validation and next step

Run `lake build`, `lake env lean -DwarningAsError=true Audit.lean`,
and `lake env lean -DwarningAsError=true` on each `*Smoke.lean`
using the pinned Lean 4.19.0 and mathlib revision. All 28 smoke modules
passed. The new axiom audit uses only standard Lean axioms, no
`sorryAx`. See the [validation log](word-diagnostics-2026-12-12-build.log).

The next steps are the direct word reconstruction / evidence bridge
(Theorem 3.3 into Theorem 5.2), the size- and thickness-preserving
normalization of nullable CFGs, and executable transition and table
diagnostics with their stated costs. Do not infer a full check of
Results A, B or C from the present checkpoint.
