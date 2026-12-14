# Checkpoint 123: retain the flagged survey's actual returned tape

Current target: `0649b246`, Proposition 9.2. Unlike a bare
acceptance statement, these local continuation laws retain the
same fixed last accepting boundary through all prior calls.

- `pending_block_after_first_exit` and
  `pending_deterministic_block_exit` are the general observed-return
  versions of the padded-command laws. They distinguish a
  return at the current accepting branch, transfer to another
  command with the same eventual return, and rejection. The
  sound direction excludes any direct internal acceptance.
- `flagged_pending_site_iff` and `flagged_pending_next_iff`
  specialize these laws to the flagged survey and its actual
  alignment at the two work-head positions.
  `flagged_pending_hit_transfer` lifts the previously checked
  OR update of the two probe modes to this same eventual
  return configuration.
- `flagged_post_is_first_return` bridges existential live
  return boundaries with a real first return carrying an
  arbitrary predicate of the tape. At the last comparison,
  `flagged_final_return_iff` requires exactly the expected
  count and exposes the unchanged tape, with both heads
  restored. An enclosing round can therefore inspect the
  actual bit in the bank rather than a shadow value.
- Replayed the standalone build, both survey regressions,
  and the new targeted axiom audit. Paper 11 snapshots and
  manuscript files are unchanged.

## Next step

Define the flagged whole-scan invariant as the count-only
bank plus the target and accumulated hit columns, fixed apart
from the hit store. Start the induction from `flagged_final_return_iff`.
For a positive remaining counter, expose the same original
nondeterministic skip and include choices using the
`Pending` continuation law. In the include branch, use the
exact returning walk contract at site 5, then
`flagged_pending_hit_transfer` and the physical increment.
Accumulate `old || hit` and compare with the existing
`Survey.flag_exact` only **after** the prior layer count is proved exact.
Then connect all rounds, meter the nested verifier, and initialize
from a blank tape. No whole-scan or standard-machine claim is closed here.
