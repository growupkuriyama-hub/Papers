# CP330 — The items that were left open

- Manuscript: the edition `a5115ff1` with the later change to Proposition 8.2(b). Crosswalk:
  [COVERAGE_DEC28_LITERAL.md](../COVERAGE_DEC28_LITERAL.md).
- New modules: `P13/PrintedGrowth.lean`, `PrintedUniform.lean`, `PrintedSemigroup.lean`,
  `PrintedDecision.lean`, `PrintedClasses.lean`, `PrintedIntro.lean`.
  Regression file: `Dec28CompleteSmoke.lean`.
- Checked for the first time: the printed algorithm for TC(s), the bound 2^{O(|G|)} without TC(s),
  the bound for rank one, the growth criterion after Lemma 6.3, LI ∨ Grp, the class table of the
  conclusion, MIX is not context-free, the examples of the introduction, the sizes O(n) of the
  example grammars and the elimination of empty components.
- Changed modules: `PrintedWitness.lean` and `PrintedCount.lean`. Lemmas were split off. The
  statements are the same.
- Still only quoted: MIX has an MCFG of fan-out two (Salvati).

The new modules contain no `sorry` or `native_decide`. The axioms used are `propext`,
`Classical.choice` and `Quot.sound`.

## Verification

VERIFICATION_PENDING
