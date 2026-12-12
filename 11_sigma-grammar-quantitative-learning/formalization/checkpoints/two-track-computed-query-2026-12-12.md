# Physical address calculation and data read in one machine

The row-major matrix query now starts from separate row, row-width,
and column-plus-one work registers rather than a precomputed address.
One fixed machine computes 1+K*i+j in a bank column, stops on the
arithmetic continuation's exact first visit, and reads the actual
matrix bit by literal input-head movement.

- `Until.replay`: a live controller execution with an explicit
  stopping node has a bounded physical *first exit* at that node.
  Microphases of another node cannot trigger the handoff.
- `compiled_computed_query`: exact matrix bit, preservation of all
  columns except the counter, accumulator and scratch, preservation
  of the computed address if scratch is distinct, and one all-prefix
  bound across arithmetic, linkage, and input access.
- Regressions run the single compiled table on an asymmetric
  3-by-3 adjacency matrix, from different initial input heads,
  with both present and absent edges and checks of the retained
  accumulator and untouched columns.

## Remaining standard-machine steps

This is a verified *query*, not yet the graph counting verifier.
The initial work tape in this theorem is a well-formed bank holding
the row, row width and column-plus-one; use the earlier blank-to-bank
initializer but still compile the population of those parameter
columns from the actual input encoding and live controller state.
Provide sound physical arithmetic/decoding for the bounded-ordinal
graph format used by the reduction; then attach the existing
inductive counting controller and prove arbitrary-branch soundness,
completeness and the end-to-end uniform log-space envelope. A useful
next milestone is an exact dispatch/return wrapper for this query,
parameterized by the calling control and the observed input bit.
Keep the word-only manuscript, PDFs, and other papers unchanged.
