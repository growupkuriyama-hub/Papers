# Checkpoint 156: physical positivity gates for all three dimensions

Source target `d87cc0a5` (introductory clarification only). Proposition 9.2 has a checked prepared
positivity gate; uniform input validation remains open.

- `positive_column_then_iff` runs the real copy/subtract comparison
  with zero as candidate. It passes a continuation exactly when the
  selected column is strictly positive and only writes scratch.
- `positive_dimensions_then_iff` composes three of these calls on
  one literal input tape. It admits the continuation iff all three
  numeric dimensions are positive, with aligned heads and protected
  bank columns preserved. The physical smoke tests acceptance and
  rejection for each of the three independent zero dimensions.
- The input to this gate is the prepared bank at its first row. The
  shape verdict in checkpoint 155 is one work cell to its left.
  Advance one cell, run the three comparisons using the already
  unconstrained `productScratch` column, and move back one cell
  before the numeric suffix. This will preserve `shapeNumbers`
  modulo the value of that scratch column.

Remaining beyond this integration: width validation and the whole
payload range sweep, arbitrary-input rejection for the complete
program, uniform standard-space closure, and the physical reduction
output transducer.
