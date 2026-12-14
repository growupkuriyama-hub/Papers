# Checkpoint 119: a real return boundary for the prepared walk

Proposition 9.1's prepared countdown walk can now be called as a
subroutine. Its acceptance is not treated as a global halt when an
enclosing machine needs to continue.

- `TwoTrack.AcceptReturn` adapts the generic Paper 11 return wrapper
  inside Paper 13. The wrapper redirects an actual accepting instruction
  to a new return state, writing exactly the observed symbol and moving
  neither head. Both directions of first-return inversion are checked,
  including arbitrary low-level choices and the real preacceptance tape.
- `returning_walk_sound` and `returning_walk_complete` characterize
  existence of a bounded successful return by the implicit-graph indexed
  walk. The witness has the same virtual debit as before.
- `returning_walk_bank` inverts every successful bounded return: the
  actual input head is zero, the work head is at the left marker, both
  markers and payload rows are available, the vertex equals the goal,
  and remaining fuel is zero. This result reuses exact first-exit
  comparison rather than assuming that the wrapper restores the bank.
- `compiled_returning_walk` exposes a successful return in the actual
  compiled binary program with four times the virtual debit and the
  existing all-prefix space bound. The return is a live encoded
  configuration, not a binary accepting halt.

The smoke file checks a matching zero-fuel vertex returns with both
heads aligned and the test tape intact, and a mismatch does not return.
These complement the existing binary halt regressions and the Lean proofs.
Replay `lake build P13`, `lake env lean -DwarningAsError=true
PhysicalCountdownWalkSmoke.lean`, and the existing axiom audit.
No Paper 11 snapshot source was changed, and no manuscript change was made.

Next: compose the local frames through arbitrary successful walk paths,
so caller-owned survey registers are also provably preserved. Then wire
the ordinal survey, counting rounds, final test and blank initialization.
The complete standard-machine statement is not yet closed.
