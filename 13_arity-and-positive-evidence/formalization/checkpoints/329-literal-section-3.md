# CP329 — Section 3 in the wording of `a5115ff`

- Manuscript: `a5115ffb`. Crosswalk: [COVERAGE_DEC28_LITERAL.md](../COVERAGE_DEC28_LITERAL.md).
- New modules: `P13/PrintedSubstitution.lean`, `PrintedOperator.lean`, `PrintedRefinement.lean`,
  `PrintedWitness.lean`, `PrintedEdition.lean`, `PrintedCount.lean`, `PrintedExamples.lean`,
  `PrintedThickness.lean`, `PrintedBoundary.lean`. Regression file: `Dec28LiteralSmoke.lean`.
- Changed module: `P13/GeneralTemplate.lean`. The template of an annotated rule, before an existence
  statement, is now the explicit recursion `template`. `exists_template` follows from it.

The new modules contain no `sorry` or `native_decide`. The axioms used are `propext`,
`Classical.choice` and `Quot.sound`.

## Verification

[Run 52278375534](https://github.com/growupkuriyama-hub/Papers/actions/runs/52278375534) at `e60b1c3f`
passed: `lake build P13` with warnings as errors, all 322 regression files and 2806 axiom queries. Only the
three axioms above occur.
