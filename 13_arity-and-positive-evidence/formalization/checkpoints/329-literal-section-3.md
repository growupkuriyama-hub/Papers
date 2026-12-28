# CP329 — Section 3 in the wording of `a5115ff`

- Manuscript: `a5115ffb`. Crosswalk: [COVERAGE_DEC28_LITERAL.md](../COVERAGE_DEC28_LITERAL.md).
- New modules: `P13/PrintedSubstitution.lean`, `PrintedOperator.lean`, `PrintedRefinement.lean`,
  `PrintedWitness.lean`, `PrintedEdition.lean`, `PrintedCount.lean`, `PrintedExamples.lean`,
  `PrintedThickness.lean`, `PrintedBoundary.lean`. Regression file: `Dec28LiteralSmoke.lean`.
- Changed module: `P13/GeneralTemplate.lean`. The template of an annotated rule, before an existence
  statement, is now the explicit recursion `template`. `exists_template` follows from it.

The new modules contain no `sorry` or `native_decide`. The axioms used are `propext`,
`Classical.choice` and `Quot.sound`.
