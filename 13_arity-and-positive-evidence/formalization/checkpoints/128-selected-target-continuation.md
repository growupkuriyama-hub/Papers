# Checkpoint 128: one selected target's exact round continuation

Current manuscript: 0649b246, Proposition 9.2.

- The concrete round dispatcher consumes every reported local flag
  at the exact restored marker and advances the work head one cell.
  Exact first-exit inversion holds for deterministic round sites.
- round_reset_pending composes the three reset calls at sites 2–4
  into the real next survey entry. The outer frame is preserved.
- round_survey_pending_iff inverts arbitrary bounded subcall
  choices with the same observed eventual return and matches
  every valid existential predecessor bit to a legal framed run.
- round_selected_target_iff links sites 2–6: after selecting one
  target, the continuation sees the unique correct predecessor
  bit, and all immutable outer columns have exactly their incoming
  contents. This is ready to be plugged into a descending induction.
- Standalone build, eight branch regressions, targeted axiom audit,
  and frozen snapshot hashes pass. No manuscript is edited.

Next: link sites 0,1,6,7. Maintain remaining-target plus accumulated
next count at most the number of vertices. After decrement use
round_selected_target_iff; when the returned bit is true increment
the next count exactly once, otherwise loop unchanged. Use the
indexed round_run_iff/round specification to identify the final
cardinality of the next layer. Then prove all rounds, their physical
charge and blank start.
