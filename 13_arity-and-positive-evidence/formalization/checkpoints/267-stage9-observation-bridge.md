# Checkpoint 267: Stage 9 Observation bridge

For the current Three blocks theorem (2.9) and the qualitative
parts of its regular-test corollary (2.10), the file
`P13/ThreeBlockObservation.lean` now connects the word-list argument
of checkpoints 264 and 266 to the paper's existing definitions.

- `test_fibre_failure_iff_blockWitness` connects failure of
  `RestrictedFibreCondition {C} t` to the intrinsic language
  pattern for a single test. It uses the actual positive typing
  and its fresh `WithOne` extension, not an arbitrary ambient
  semigroup treated as an onto word typing. In the reverse direction
  both idempotents have positive names, so they descend to the
  original semigroup.
- `test_fibre_independent_of_morphism` proves that the single-test
  result is unchanged when two onto finite typings recognize the
  same positive language.
- `family_failure_iff_some_blockWitness` checks the exact failure
  condition for a test family. The per-test reduction is semantic
  and makes no assumption that independently supplied automata
  use the same type space.

The module and its imported smoke check pass under Lean 4.19 and
the pinned mathlib. The three named axiom checks use only standard
axioms and no `sorryAx`. The quadratic-time decision in Corollary 2.10
remains to be verified as an executable, budgeted algorithm.

Other open work: the whole 37-claim bilingual reconciliation, the
revised fixed-cap learning and Boolean decision, and the full
clean build plus old/new regression inventory. The previous complete
audit is still scoped only to its earlier baseline.
