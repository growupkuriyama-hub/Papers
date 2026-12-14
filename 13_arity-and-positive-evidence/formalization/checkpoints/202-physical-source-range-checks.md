# Checkpoint 202: physical source range checks

Two reusable physical checks for the source domain are now linked
to their exact mathematical predicates:

- On a prepared source bank, the start state is strictly below the
  state count and the alphabet is nonempty exactly when the domain
  guard permits the continuation. All but its shared scratch column
  survive. Equal start and state count fails the physical subtraction.
- On a parsed, correctly shaped header, the physical transition sweep
  permits its continuation exactly when every transition value is in
  range. It reads the transition prefix only, never the final flags;
  the continuation starts immediately after the last transition bit.
  The proof transports the raw input cells to the pure validator's
  literal table representation. A true final flag is allowed even
  when the same bit would be an out-of-range transition code.

The exact source width and the end-to-end raw routing remain to be
connected. Neither this checkpoint nor the shape check is a totalized
source reduction. No manuscript or PDF changes.
