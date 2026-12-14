# Checkpoint 95: computed one-sided inclusion and prefix updates

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- The left thickness is computed from the original numbered rule
  roster. Marks use integer positions, and can either be at the
  designated rule or pass through exactly one child. The emitted
  weighted rules give the exact original min-plus chart. The measured
  maximum of marked start entries is the least left thickness;
  infinite entries are not treated as a finite zero. Every finite
  intermediate cell obeys the existing explicit bit-width bound.
- The two actual membership queries are charged for each bounded
  exponent candidate. For inclusion it is enough to check the
  *whole bounded product cover*: additional words cause no error,
  since the left grammar must accept each tested premise. This
  recovers the exact one-sided equivalence under the printed promise.
  `oneSidedFull` gives the same implementation's polynomial budget
  in grammar sizes and the left thickness, at the stated fixed caps.
- Ordinary/reduced prefix updates execute the exact first-repeat
  state rule. Their saved sample is a suffix of the reversed observed
  prefix; the query and repeated-word comparison costs are therefore
  bounded by the full prefix cost. The separate hypothesis materialization
  was already charged in checkpoint 94.

The build includes positive and negative inclusion regressions,
a checked least thickness of 3 on a native two-component example,
and an empty-word negative control. No manuscript, PDF, vendor, or
Paper 11 source changes.
