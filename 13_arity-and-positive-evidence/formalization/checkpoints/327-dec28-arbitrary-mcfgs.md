# CP327 — Theorems 2.7 and 2.9 for arbitrary MCFGs

- Manuscript: `8a01a4f44f32898b1832699e93f71e8f1eb79a73`. Crosswalk: [COVERAGE_DEC28.md](../COVERAGE_DEC28.md).
- Lean sources: `87c3432bc772c49beabf14f738fe2ef8e1260f21` on the branch `13/lean-general`.

## Verification

[Run 52143080573](https://github.com/growupkuriyama-hub/Papers/actions/runs/52143080573) on that commit passed:
`lake build P13` with warnings as errors, all 321 regression files, and
2723 axiom queries. Only `propext`, `Classical.choice` and `Quot.sound` occur.
The scan for `sorry`, `sorryAx` and `native_decide` passed.

## New proofs

All for trim MCFGs with possibly empty components, any templates and any rank.

- Lemma 4.2, and Theorem 2.9 for one or more holes.
- Proposition 3.5, Corollary 3.6 and Propositions 3.7, 3.9 and 3.10.
- Theorem 2.7 (a) with one computable operator, and (b) with success required
  for all targets. Good presentations are presentations in this sense.
- The conservative learner for these targets.

## Differences from the printed proofs

- Lemmas 5.3 and 5.4 are replaced by `General.dense` and
  `General.records_determine`. Copies are collected inside the component that
  contains them. The printed lemmas are checked for good presentations only.
- Lemma 4.2 uses a parse of least height.
- Corollary 3.6, Step 1: the last letter of every nonempty component is moved.
  This needs no information about empty gaps from Lemma 2.4(c).
- Corollary 3.6, Step 2: a short context is a short completion of the partial
  word with the words around as slots. No chain of annotated rules is needed.

The step count of the conservative learner has no theorem. The correspondence
between prose and Lean was made by an AI and has not been reviewed independently.

## Addendum: revision of Lemma 2.4(c) and Corollary 3.6

The manuscript now prints both changes to Corollary 3.6, and Lemma 2.4(c) with the
bound |V|τ and without the statement on gaps (`General.short_around`).
[Run 52146944431](https://github.com/growupkuriyama-hub/Papers/actions/runs/52146944431) on `0e49ac78a761f8036736683e1b6608add7c7c666`
passed, with 2,724 axiom queries.

Section 5.2 of the manuscript now collects copies inside each component, as the
Lean proof does. The Lean sources did not change for this revision.
