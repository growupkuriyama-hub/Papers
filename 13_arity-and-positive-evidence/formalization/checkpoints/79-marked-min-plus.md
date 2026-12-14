# Checkpoint 79: exact left thickness and inclusion test

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
This checkpoint makes the test in Corollary 8.1 executable without supplying
the left thickness. Only Paper 13 Lean sources and coverage records change.

- For each original rule (p), the weighted rule image uses states
  ((X,mathrm{marked})). A true bit can pick the current (p) or be
  routed through a single child. This suffices for an existential
  occurrence, and uses at most rank + 2 images per rule.
  Unmarked, marked, and reverse lifts preserve exactly total tuple length.
- Finite costs and impossibility are distinct. Minimum-nodes
  tie-breaking among trees of cost at most the requested budget eliminates
  repeated labels on each branch, so the eager height-indexed min-plus
  array has only (2|N|) layers. The original rule-thickness inequality
  is equivalent to comparing the maximum of its marked start costs
  against the budget. The executable decision uses the same inventory
  and two query charts, at this computed bound floored at one.
- A finite cell uses at most
  ((1+lfloorlog_2(g+1)floor)(2g+1)+1) bits under the stated
  conservative estimate. The metered dense table scans the actual
  emitted rule list, counting arithmetic and vector reads; its
  exact equivalence to the earlier table and polynomial debit are
  checked. A doubling input pair and an unsupported zero-cost cycle
  are regression controls.
- No claim about aggregate bit-complexity for entire inclusion yet.
  Rule enumeration and the two native query charts, including
  the cost of their rule-instance materialization and mark equality,
  must be accounted for separately. Other pending items remain in
  `COVERAGE.md`.
