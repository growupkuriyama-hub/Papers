# Checkpoint 118: exact physical countdown walk

This replaces the tentative status in the earlier checkpoint 118 draft.
The target is the prepared countdown-walk part of Proposition 9.1, not
the complete automaton-input NL theorem.

## Verified statements

- `oracleWalkRefinement` relates the four-site controller and live physical
  bank to the indexed walk. Its soundness covers arbitrary low-level choices,
  not just the choices used by the completeness construction.
- The fuel tests and final comparison have exact deterministic first exits.
  A nondeterministic selection is either rejected or returns a legal ordinal
  while updating only its designated registers. The following physical tick
  computes the raw edge oracle, moves or stutters, and decrements positive
  fuel exactly once. An early halt inside any local call cannot be accepting.
- `compiled_oracle_countdown_walk` is an iff on the actual binary work tape:
  from a prepared bank the compiled program accepts exactly if the goal
  is reachable by a walk within the fuel allowance, on the implicit
  transition-table diagnostic graph. Repetitions at the goal pad a shorter
  indexed witness; no assumed oracle is used.
- `compiled_oracle_countdown_walk_charged` adds the explicit successful-witness
  time bound of four times the sum of three local debits per move and two
  final comparison debits. The bound on the work head holds at every
  binary prefix.

## Verification and next step

Replay with `lake build P13`, `lake env lean -DwarningAsError=true
PhysicalCountdownWalkSmoke.lean`, and the standalone `Audit.lean`.
The new smoke file tests both final-comparison outcomes on the actual
compiled binary tape and tests the edge and stutter cases on the indexed
one-step function. It does not replace the quantified proof. Replayed
regressions include move search, physical vertex selection, and the
prepared table oracle. The vendored Paper 11 files are unchanged.

Next, make the walk return to a caller instead of halting the whole
machine and preserve the calling survey's counters; then implement the
survey, counting rounds, and blank-start composition. Neither the
overall standard-machine closure nor the empty-deletion clause of
the printed Lemma 6.4 is claimed.
