# Checkpoint 176: preserve output at an exact physical handoff

Source `86e202a2`. No manuscript changes.

- `driver_live_emit_before` synchronizes a command's return event
  with the absence of any earlier exit from its microsteps.
- `replay_until_writer` lifts any register run that stops upon first
  entering a designated node to one physical first-exit trace. The
  exact emitted word, all-prefix space bound, debit and frame refer
  to that same trace, so none is inferred from a different run.
- A unary field call now proves its exact first exit and emitted
  delimiter/count string at once (`physical_unary_field_first`).
  The previously verified binary replay and compiler remain unchanged.
- Standalone build, the three physical writer regressions, four
  named axiom checks and all 211 copied hashes were run.

Next: preserve output under linked source calls, then join the three
unary fields and connect them to the selected-cell writer. The
complete diagnostic reduction still needs the fixed generating loop.
