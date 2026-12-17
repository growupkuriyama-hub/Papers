# Inductive counting as explicit indexed-machine execution

This supplements Proposition 6.3; it does not change the manuscript.
Previous checkpoints certify the mathematical counting relations. Here a single
program returns reject, an accepting result, or a successor configuration on
each label. No configuration stores a path, a vertex list, or a reached set.

- `IndexedMachine`: exact execution semantics for local transition code,
  nested calls, constant parameters, sequencing and terminal guards. The
  input to `replay` is proof/test material, not a machine register.
- `CountingSurveyMachine`: the inner scan ticks down the ordinal counter.
  Each count choice must execute a successful bounded walk before the candidate
  can affect the total or flag. `survey_run_iff` translates both directions.
- `CountingRoundMachine`: the next-layer scan compares every inner survey
  against the certified previous total before updating its own accumulator.
- `CountingExecutionMachine`: starts with the exactly-one depth-zero layer,
  executes the required rounds, and runs a final exact-total target survey.
- `CountingWorkTapeMachine`: `not_accepts_iff_machine_run` applies the
  actual execution semantics to packed configurations, including cyclic
  source machines and paths shorter than the cutoff.

The code currently has natural-number registers. This checkpoint does not yet
verify preservation of all finite register capacities on every branch, or
compile the indexed uses of read-only transition lookup and arithmetic to a
fixed binary work-tape instruction table. Therefore it is not a class-level
formalization of NL = coNL. See the matching .log for the checks.
