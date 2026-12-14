# Checkpoint 259: preserve two simulated machines across an instruction

The manuscript is unchanged. The virtual feeder now has a common
physical implementation of a selected instruction in an actual
delimited bank. The upstream and downstream saved configurations
occupy disjoint indexed columns; low scratch is reused.

- The packed work tape is patched at the recorded head; both
  input and work heads really perform their checked moves. The
  returned control tag distinguishes success from either boundary
  failure, and all other protected columns remain identical.
- Accept and reject produce their distinct status tags. On a
  legal next instruction the new control, heads and work bits
  are installed. On a failed move the rejecting status is installed
  and the discarded machine's mutable fields are intentionally not
  observed. The other machine and the replay cursor remain protected.
- Seven native regressions passed: accept/reject, successful moves
  and edits in both saved banks, both boundary failures, and a
  deliberately wrong nonrejecting expectation. The smoke fixture
  does not demand restored mutable registers after a failed move.
  Standalone build, four named axiom checks, no sorryAx and 211
  frozen hashes passed.

The next links are physical observation/dispatch, repeated upstream
execution with a replay reset, and the downstream simulation and
blank starts. The standard-model closure is not complete here.
