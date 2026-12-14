# Checkpoint 113: structural edge guards and serial physical calls

Proof baseline: `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- The exact diagnostic virtual edge splits into one structural guard
  dispatch and at most one job: a constant, a single-letter pair
  transition test, or the full alphabet scan. The three live-to-live
  routes are phase-disjoint. This yields at most `2*m` table-cell
  queries for positive alphabet size `m`.
- All six structural tests are compiled from fixed lists of equality and
  disequality comparisons. The arithmetic case of the read guard tests
  a positive old countdown before comparing the decrement. This rules
  out a spurious zero-to-zero read edge.
- Each guard can be called on an actual binary tape with decoded fields.
  A comparison mismatch takes the short-circuit exit; the routine
  preserves the entire bank and both head positions and bounds all
  prefixes. Executable checks cover a match, first and second
  mismatch, all diagnostic routes, and deliberate negative controls.
- An aligned first-exit contract composes physical routines and charges
  every handoff. Its division instance implements any finite validated
  schedule, preserving all non-scratch registers except for the
  specified quotient and remainder updates. The `physical_field_guard_first`
  and `physical_division_schedule` lemmas do not assume an indexed
  arithmetic oracle or construct a whole transition-graph row.

Physical unpacking of the raw diagnostic ordinal, allocation of both
vertices in a shared call, integration of the individual structural
test outcomes with actual letter scans, and the outer physical counting
controller remain separate obligations.

Verification: standalone build, 114 executable regression files, and
1,573 axiom inspections passed; no warnings or placeholders.
