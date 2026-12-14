# Checkpoint 111: literal table-cell and pair-graph queries

Proof baseline: `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- An actual source routine streams a consecutive input block into
  a binary register and stops immediately after the last bit.
  The bound charges each physical prefix and an explicit number
  of fixed-bank scans. It reads literal input symbols and never
  has a table stored in the workspace.
- A table-cell query computes both row-major products from the
  supplied state and letter registers, seeks the resulting first
  bit of the original table tape, and streams the whole addressed
  cell. Its result is the exact numerical target state.
- An executable list of nondestructive register copies initializes
  the destructive field registers from protected parameters.
  This yields a reusable cell call, then two composed calls
  for one concrete pair-graph transition: the first result is
  protected while the second consumes a different stored state
  with the same letter. The output and the actual input-head
  return position are exact. Executable replays cover the cell,
  repeated pair queries, and deliberately wrong results.
- The pair reader now supplies the primitive needed for virtual
  graph edges. Decoding the full diagnostic vertex, testing its
  structural guard, scanning the alphabet to combine pair
  queries, and plugging that virtual graph into the outer
  physical counting controller remain open. This checkpoint
  is not an end-to-end standard-machine proof of Proposition 9.1.

Verification: standalone build, 112 executable regression files, and
1,539 axiom inspections passed; no warnings or placeholders.
