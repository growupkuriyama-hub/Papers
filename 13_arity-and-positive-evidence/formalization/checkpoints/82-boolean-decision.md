# Checkpoint 82: complete Boolean emptiness under two holes

Target: provisional-final Paper 13, `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- The one-coordinate carry invariant is exact in both directions.
  Vector transitions use one common coefficient-bit column, with
  explicit finite bounds on each carry. The accepting set is the
  computed set of states from which a zero high-order output suffix
  can reach zero carry. Nondeterministic projection therefore accepts
  all padded spellings of exactly one linear set, as defined in
  checkpoint 81.
- Determinization uses explicit subsets, unions all linear codes for
  each language, and finite product reachability tests an arbitrary
  Boolean predicate on the individual acceptance bits. Both existence
  and nonexistence are verified. No external Presburger axiom and no
  assumed semilinear oracle are used.
- The overall driver enumerates a common positive bounded product
  containing the normal-form range. It computes the decorated product
  grammar and all label rosters from the input alphabet/nonterminal
  rosters. The all-zero exponent vector is tested separately as the
  empty word; a nonzero test prevents its accidental acceptance as
  an all-false positive membership vector.
- Theorem 8.2: `boolean_decision_exact` and `boolean_empty_exact` give
  the actual computable promised decision; `inclusion_decision` and
  `equivalence_decision` are its two-language instances. No complexity
  claim is added. Regression checks include disjoint singleton
  exponent sets, their common complement, and zero padding.
- Other remaining targets: fixed-cap aggregate runtime; concrete
  non-adjacency normalization; Appendix A/B and the ancillary
  standard-machine complexity bridge; the printed locking claim in
  Lemma 6.4 keeps the earlier nonempty-scope discrepancy.
