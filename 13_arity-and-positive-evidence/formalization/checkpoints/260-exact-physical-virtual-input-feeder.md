# Checkpoint 260: physical virtual input without a stored output

The manuscript and PDFs are unchanged. The common virtual-input
feeder is now an exact finite program on a prepared physical bank.

- The selector reads the actual saved state, the original read-only
  input (then rewinds), and the addressed packed work bit. The chosen
  local instruction and its emission are those of the original
  deterministic writer, including output on the accepting step.
- The physical tick updates only its allowed caller columns. The
  finite dispatcher repeats on a live status; induction on a real
  accepting trace proves an exact bounded replay. Truncation from the
  unbounded writer preserves both the states and the emission stream.
- The reset uses the downstream head as its sole requested virtual
  address, clears only upstream mutable fields and the cursor, and
  then reruns the writer from its initial configuration. With the
  retained prefix count and addressed bit, the physical classifier
  returns the exact one of four input symbols and keeps the entire
  downstream bank intact. No actual list of output bits is kept.
- Standalone build, ten named axiom checks without sorryAx, and all
  211 frozen hashes passed. The proof-level smoke test instantiates
  the whole physical feeder for a concrete writer that emits on its
  accepting step; the stronger long-running native tests are not
  counted as passed in this checkpoint. Earlier native tests cover
  the physical cursor, markers and instruction components.

Still open: full downstream closure. A downstream packet must use
the feeder and the original choice, emit only its own optional bit,
and repeat against the downstream state. The controller's
all-prefix bound must cover rejected branches too. Finish the blank
startup and the two standard-model applications before stating
unconditional Proposition 9.2.
