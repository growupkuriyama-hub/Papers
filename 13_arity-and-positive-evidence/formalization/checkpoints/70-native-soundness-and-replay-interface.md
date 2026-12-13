# 70: Actual hypothesis soundness and rule replay interface

Target: fixed manuscript `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
Base: merged PR #548.

- The typed-distribution invariant is proved by induction on
  every actual native hypothesis tree. At the fresh start, direct
  raw constants are in the data; tested links start at an
  observed name and then preserve membership. This proves
  `native_sound` in every promised comparison language containing
  the sample, without asking for a grammar for that language.
- The ordinary and reduced executable hypothesis builders cover
  all observations, including the empty-word bit, and each has
  the corresponding comparison-language soundness theorem.
- The bounded-product inventory now applies a verified executable
  regular-language filter to the fixed bases, and enumerates the
  exact regular cover up to the longest datum. The uncapped
  reduced version uses that actual length as its rank cap.
- A chosen certified test is a real native rule, and it can be
  replayed with any given appropriate named child subtrees.
  A witnessed root name gives a checked native start link.
- Still separate: realize the target rule/type annotations and
  pass the whole witness set to this replay interface, prove the
  sparse conversion at the target presentation level, and account
  for the aggregate fixed-cap time. Theorem 2.3 and Propositions
  7.3/7.5 remain partial. The manuscript and vendored P11 were
  not changed.
