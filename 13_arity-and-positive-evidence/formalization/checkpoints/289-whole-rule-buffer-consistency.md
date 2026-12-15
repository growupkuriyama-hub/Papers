# 289 — Consistent buffering across every row of one native rule

The native linearity certificate implies the complete list of buffers
is indexed exactly once by every child component. A single tuple
assignment therefore realizes the requested edits in all rows
simultaneously, including occurrences of one child split across
different output rows. Lean verifies equality for each actual native
core evaluation after its necessary head suffix; it does not assume
row-local decorated tuples can be chosen independently.

Warning-as-error and two named axiom audits passed with no sorryAx,
and executable lookup tests distinguish two components of one child.
The remaining steps are to realize the whole assignment by the private
unary rule chains, combine the core/head/child labels in a finite
presentation, and transport and recover actual parse trees with size,
rank and rule-thickness bounds.
