# Checkpoint 136: input-dependent bank widening on the actual machine

Target: stage-4 manuscript `606e14b5`. Proposition 9.2 remains partial.

- `plant_fence_first` reaches the right delimiter, retreats a
  **compile-time fixed** distance, marks the original row boundary,
  and rewinds. Its replay proves the precise tape change.
- `grow_round_marked` joins the first original-row mark to rewind
  and a fixed padding call. `grow_loop_finished` verifies the
  actual fixed loop by the decreasing unmarked-row count. The
  fixed controller does not depend on the original width or on
  how many loops run. Each successful mark leaves the original
  length and every nonscratch column intact.
- `blank_fence_bank_first` connects the input-length bank to that
  fence and proves all original tag bits start zero and all high
  storage cells except the fence are zero. `blank_grow_first`
  joins it to the real loop. In particular, pass the constants
  22 and 8: on an input of N bits, the **single fixed machine**
  starting blank has exactly `9 * Length.width N + 22` rows at
  the exhausted-fence exit. The theorem checks the work-head
  bound at every prefix and preserves the actual input length
  in the original column zero.
- Regressions execute actual planting and a mark/rewind/pad/retest
  cycle. The declaration audits use no placeholder axioms.

Next: turn the old fence into a regular zero payload cell,
rewind and clear scratch column one. That gives an ordinary
aligned bank at the right input-dependent width. The remaining
machine must read and validate input dimensions, distinguish
raw payload from the dimension encoding, populate the concrete
registers and link to `fixed_prepared_test`. No blank-start
acceptance theorem for Proposition 9.2 is claimed yet.
