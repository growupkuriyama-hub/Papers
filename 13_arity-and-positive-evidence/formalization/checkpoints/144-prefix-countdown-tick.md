# Checkpoint 144: one actual prepared countdown tick on the prefix

Manuscript source `606e14b5`, Proposition 9.2 remains partial.

- Direct Lake-environment checks of the affected modules certify
  `physical_prefix_walk_selected_move`,
  `physical_prefix_seeded_walk_move` and
  `physical_prefix_countdown_tick` against checkpoint 143. The actual
  footer input is threaded through the edge call, two-bank seed
  and register updates. The exact outcome is the same edge move
  or stutter, with a positive fuel counter decremented once and
  all protected caller columns retained. Old raw APIs are wrappers.
- This is the single-tick contract, not the complete counting run.
  Next generalize `walkStepRel` and `WalkDetReport` to separate
  actual input length from (nmw), then carry the same prefix input
  through the walk refinement, survey and full layer induction.
  Preserve forecasts and phase debits; the one-tick result already
  has the unchanged raw time bound. Combine with `blank_rewind_first`.
- Re-run standalone `lake build P13`, the targeted smoke tests and
  the axiom audit before integrating the branch. Manuscript unchanged.
