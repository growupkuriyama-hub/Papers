# 61: Exact rank-two good-MCFG necessity for Theorem 2.4

Target: fixed manuscript `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
Base: merged PR #539.

- `LowerFiniteDepthGrammar` removes the unused tagged nonterminals
  of the witness without changing the language or increasing the
  rule-table size or witness lengths.
- `FanOneRule`, `FanOneGrammar`, `FanOneMarked` and `FanOneSize`
  translate positive CFGs into good fan-out-one MCFGs. Each occurrence
  of a CFG nonterminal is its own child slot. The ordered, non-adjacent
  shape, exact yields, marked occurrences, count, and rank are checked.
- `independent_test_good_mcfg_family` gives a single test plus a
  family with rank at most two, one actual start, and linear
  presentation size and successful rule-use thickness. The family
  is applicable under any substitution typing. The only word passing
  the test has length at least `2^n`.
- `good_mcfg_rankTwo_oneSlot_implies_fibreCondition` rules out
  every uniform polynomial, not only any fixed degree.

Still open for Theorem 2.4: connect the arbitrary fan-out-one native
MCFG model back to the already checked CFG upper bound, and assemble
the quantified implications in one audited statement. The manuscript,
PDFs, and vendored P11 assets were not changed.
