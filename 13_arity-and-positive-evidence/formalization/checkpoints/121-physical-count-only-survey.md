# Checkpoint 121: exact physical count-only survey

The target is the current manuscript at `0649b246`, Proposition 9.2.
The first complete descending ordinal scan on the prepared implicit
diagnostic graph is now checked.

- The fixed eight-site dispatcher compares a remaining-ordinal counter
  with zero, decrements it, and makes one skip/include choice per ordinal.
  On inclusion, three exact copy blocks prepare the source, target and
  fuel of the real returning walk. They preserve the five outer counting
  columns. Only a successful returning walk can move to the increment
  site. An increment then returns to the scan; at zero remaining, acceptance
  requires equality of the counted and declared totals.
- `survey_accept_first_command` inverts arbitrary command choice traces
  at the actual padded return boundary. Deterministic reports permit
  only their unique active result; the selected path command has its own
  nondeterministic correctness relation. No hidden oracle, tape copying,
  or early successful halt is used.
- `physical_count_survey` is the exact prepared acceptance recurrence,
  including the all-choice soundness direction. The invariant
  `remaining + count ≤ number of vertices` prevents counter overflow.
  `compiled_count_only_survey` lifts it to binary steps with the
  all-prefix space bound. `count_only_survey_iff_le_layer` explicitly
  distinguishes sound verification of a claimed count from exact
  measurement: every smaller count may pass.
- The new actual binary regression uses a depth-zero walk in a tiny
  implicit diagnostic graph. It accepts a skip and a generally valid
  include, and rejects inclusion of a nonreachable vertex. No literal
  graph is substituted for the input transition table. Replay
  `lake build P13`, `lake env lean -DwarningAsError=true
  PhysicalOrdinalSurveySmoke.lean`, and the standalone axiom audit.

Next formalize the included vertex's hit flag for the round's exact
`stutteringEdge` predicate, propagate the flag through the same descending
recurrence and meter successful survey branches. Then link the counting
rounds using exact prior layer counts, do the final target test, and
initialize the prepared bank at blank start. The complete standard-machine
NL claim is still open.
