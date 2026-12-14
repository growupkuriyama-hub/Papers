# Checkpoint 129: exact full prepared counting round

Current target: 0649b246, Proposition 9.2. The entire one-round
first-return contract is verified, not just its selected-target
callback.

- Exact tests at sites 0, 1, 6 and 7 now recover the true zero or
  positive remaining case, exact predecessor-hit increment or
  nondestructive miss, and final unchanged return bank.
- physical_counting_round proves the full descending induction.
  The actual returned count equals the incoming accumulator plus
  the number of targets with a true predecessor test. The
  remaining-plus-count invariant rules out overflow.
- round_predecessor_exact handles the zero-length path via
  stuttering and identifies the predicate with the next layer.
  Thus physical_round_first_return_exact characterizes the
  next layer cardinality on the genuine prepared tape return.
  It uses the exact old cardinality supplied by the caller.
- The standalone build and targeted axiom audit passed. A new
  actual two-track zero-remaining regression checks the human
  readable return counts, an independent preserved register, and
  both head positions. No compiled program, manuscript, or frozen
  Paper 11 file was edited by this checkpoint.

Next: lift a universal return-bank/frame and meter for the full
round, then actually re-enter the next round with the newly
computed cardinality and updated depth. Close final target check
and blank initialization. Do not claim the end-to-end standard
binary-machine theorem complete yet.
