# Checkpoint 130: universal prepared round return

Target: manuscript `0649b246`, Proposition 9.2 (partial). The previous
result characterized a return with an observed count. This checkpoint
recovers the aligned tape and valid bank from **every** bounded first return,
even if the caller's postcondition constrains any part of the returned tape.

- `round_survey_post_sound` inverts the nested physical survey against an
  arbitrary postcondition and recovers the actual aligned return.
- `physical_round_post_shape` carries the exact width, separators and frame
  through every reachable decrement, scan and tally. The returned target
  counter is zero. The frame excludes the round's target and next-count
  registers and the survey scratch registers; it protects any other
  read-only caller column.
- `physical_round_return_sound` and `physical_round_return_complete` expose
  matching bounded soundness and completeness contracts, with the exact
  next-layer cardinality, given a certified previous cardinality. These
  are physical tape properties, not simulation tests.

The standalone build, actual zero-round and flagged-survey regressions,
seven declaration audits and all vendored source hashes were checked.
Next: join this callback to the physical depth loop and final sink query.
The preconditions still include a prepared bank. Whole-witness debit,
blank initialization and standard-machine closure are not claimed.
