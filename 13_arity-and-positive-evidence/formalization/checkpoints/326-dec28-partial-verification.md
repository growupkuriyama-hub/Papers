# CP326 — Partial verification of the 28 December edition

- Manuscript: `8a01a4f44f32898b1832699e93f71e8f1eb79a73`. Crosswalk: [COVERAGE_DEC28.md](../COVERAGE_DEC28.md).
- Lean sources: `301d2fd12599acf6469f016d2619377ae10fe6cd` on the branch `13/lean-dec28`.

## Verification

- [Run 52133279053](https://github.com/growupkuriyama-hub/Papers/actions/runs/52133279053) on that commit passed:
  `lake build P13` with warnings as errors, all 319 regression files, and
  2,689 axiom queries. Only `propext`, `Classical.choice` and `Quot.sound` occur.
  The scan for `sorry`, `sorryAx` and `native_decide` passed.
- [Run 52127845613](https://github.com/growupkuriyama-hub/Papers/actions/runs/52127845613) on `8a01a4f4` passed for the
  earlier sources alone: 317 regression files and 2,672 axiom queries.

## New proofs

- Lemma 2.4 (a), (b) and (c) for arbitrary MCFGs, with possibly empty components.
  The state in (c) records gaps of the yield of the node itself, as in the
  corrected text. The bound is quadratic in |V|. The printed bound is linear.
- Lemma 3.11 for the conservative learner.
- Proposition 8.2 (a), (b) and (c).
- Theorem 2.7 as a dichotomy and Theorem 2.9 as an upper bound, for good
  presentations. The language of the empty word is a target. Theorem 2.7(b) has
  its printed scope.

## Open

The ten entries marked good in the crosswalk need proofs for empty
components at fan-out two or more. See [TODO_GENERAL_MCFG.md](../TODO_GENERAL_MCFG.md).
The correspondence between prose and Lean was made by an AI and has not been
reviewed independently.
