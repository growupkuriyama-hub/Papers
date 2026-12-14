# Checkpoint 159: exact width gate on a positive prepared footer bank

Source target `d87cc0a5`; this is not yet a blank-start rejection
theorem or full Proposition 9.2.

- `width_bank_first` computes the two exact endpoints
  `Length.width (states-1)` and `Length.width payloadLen+1`, using the
  real two-track bit-length call twice. The power and comparison
  columns may retain scratch, but all five touched columns are named.
- `interval_bounded_first` compares an argument with both endpoints,
  allowing equality. There are at most four checked arithmetic sweeps.
- `checked_width_then_iff` connects the prepared-bank test to any
  genuine continuation. It can run only when both width constraints
  hold. Input head, markers, row count and all columns outside the
  stated five are retained.
- The concrete interval controls exercise both strict failures, both
  endpoint equalities, a singleton interval and a reversed interval.

Next: put this callable gate after the three positivity checks, erase
the five scratch columns before numeric initialization, and prove exact
acceptance on valid represented tables and rejection of invalid width
from a blank tape. Then perform the cell-range sweep.
