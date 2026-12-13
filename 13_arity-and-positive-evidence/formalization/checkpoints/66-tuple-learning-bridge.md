# 66: Good tuple operations, reduced names and finite search interfaces

Target: fixed manuscript `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
Base: merged PR #544.

- `ContextTemplates` interprets any positive-gap context as a good
  unary template. `TupleInduced.induced` places this above a chosen
  rule and a distinguished child in an actual two-level frame,
  producing an induced context that works on every positive tuple.
  `TupleLearning.signature` verifies the typed sorted interface
  for good MCFG operations and `promise` verifies its substitution
  condition. The closure law is not assumed in the concrete model.
- `ReducedNames` reduces each context word and name component without
  changing sizes, types, or filled-word distributions. Whole-word
  reduction preserves membership in every promised language and the
  finite sample image in the fixed bounded regular language has the
  proved cardinality and length-plus-one cost.
- `BoundedWordEnumeration` enumerates fixed products by exponent
  vectors bounded by the word length. Its finite list is exact,
  even when a basis word is empty. Its size is at most
  `(l+1)^number_of_bases`, before any regular filter.
- `FiniteRuleChart` is executable saturation on a fixed finite
  table of rule instances. It stabilizes by the number of entries
  and is sound and complete, including unit cycles. This verifies
  the generic chart core, **not** yet the translation from actual
  MCFG substring entries, their polynomial candidate bound, or
  the full learner running time.

Next: construct the exact finite data-to-rule selection (ordinary
and reduced), and instantiate the chart on MCFG substring tuples.
Theorem 2.3 remains partial. The manuscript and vendored P11
sources were not changed.
