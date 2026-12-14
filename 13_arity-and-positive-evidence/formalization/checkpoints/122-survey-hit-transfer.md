# Checkpoint 122: exact physical hit transfer for the flagged survey

Current manuscript: `0649b246`; open standard-machine portion of
Proposition 9.2. The underlying prepared count-only survey is already
exact. This checkpoint verifies the extra local tests for the hit bit.

- The actual twelve-site flagged dispatcher uses the same ordinal
  countdown and re-entrant reachable-witness call. In matching mode it
  compares the included ordinal with the saved target. In neighbour
  mode it makes one real oracle-backed move and compares the result
  with the candidate. That comparison equals the stuttering-edge
  predicate, including the diagonal, with no second edge query.
- `flagged_survey_probe_reports` certifies both prepared probe modes,
  and `flagged_survey_store_bit` checks the physical conditional write.
  An old true flag is never cleared. Loading the round target into the
  scratch candidate and updating the hit field preserve unrelated
  caller columns.
- `flagged_hit_transfer` is an iff on actual acceptance from the probe
  site versus the count-increment site on the resulting tape; its
  continuation invariance uses the exact frame and the OR of the old
  and new hit. In particular an oracle call ending at the first
  payload position does not advance the head one more time.
- `accept_block_after_first_exit` works for arbitrary heterogeneous
  padded block layouts. `first_return_postcondition` relates the
  enclosing actual first return to the last live accepting boundary
  and a predicate of its tape. It is available for the flagged scan
  induction and the outer counting rounds.
- `PhysicalFlaggedSurveySmoke.lean` executes the actual two-track
  matching-mode dispatcher through local inclusion, hit and no-hit
  tests, and a nonzero hit that must survive a miss. The abstract
  adjacency regression covers diagonal stuttering separately. These
  tests do not assert end-to-end correctness of the neighbour-mode
  scan; its local probe proof is quantified.

Next: annotate the flagged ordinal scan invariant with the accumulated
Boolean and use `first_return_postcondition` to read it from the actual
returned bank. Prove the full descending and witness-debit inductions,
then link the exact-count layer rounds, final target flag, and
blank-start allocation. Overall Proposition 9.2 remains partial.
