# Checkpoint 257: the physical replay cursor step

The manuscript is unchanged. A finite routine on the actual delimited
two-track bank now implements each update of the virtual-output cursor.

- A silent instruction returns immediately with the tape unchanged.
- For an emitted Boolean, a nondestructive, physical equality test
  compares the requested ordinal with the count. Exactly on equality
  the finite output bit is copied into the latch. Then the count is
  incremented once, with a checked no-wrap bound.
- The proof preserves both markers, both head positions, the total
  width, and every register except the count and the latch. The
  latch stores the Boolean (a missing hit reads false); the separate
  range information proves whether a marker or a real bit is needed.

Standalone build and named axiom check (no sorryAx), all 211 frozen
hashes and five native regressions passed: silence, true and false
at the addressed ordinal, an unmatched bit, and a deliberately
wrong expected latch. The initial test fixture reused the zero
column for the one constant; corrected before recording this pass.

Still pending: connect the cursor to the physical simulator, then
return both end markers, certify blank startup and close the two
standard-model virtual-input applications. This is not yet an
independent formalization of Proposition 9.2.
