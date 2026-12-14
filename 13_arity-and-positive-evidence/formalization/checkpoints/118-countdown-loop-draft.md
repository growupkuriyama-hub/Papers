# Checkpoint 118 draft: four-site countdown loop

Base: checkpoint 117, merged by PR #596. The two target modules
build with warning-as-error and six named results have passed their
axiom inspection. This is deliberately not integrated into the
umbrella module or described as a closed physical walk.

Available:
- `OracleWalkController.lean`: concrete fixed-control sequence
  of fuel comparison, nondeterministic strict selection, physical
  seeded countdown tick, and final goal comparison. A mismatching
  fuel comparison branches to selection; an equal-to-zero result
  branches to the finish comparison. Invalid guesses reject.
  Selection and a completed tick are already aligned at the bank
  entry; arithmetic comparisons return at the left delimiter.
- `OracleWalkSemantics.lean`: indexed four-site state machine and
  equivalence with the existing at-most-k walk. Exact k steps are
  enough because choosing the current ordinal always permits a
  stuttering move. This is not yet an equivalence with the tape
  dispatcher.
- `BoundedCommandBlocks.lean`: graph-independent prefix of Paper
  11's `TwoTrackCommandBlocks.lean` at checkpoint 117; imports
  adapted for Paper 13. Literal table lookup is not included.

Next proof:
1. Instantiate `CommandLoop.Refines` with the four states, fixed
   dimensions, caller-reachable rows, protected columns, numerical
   current/goal/fuel, and the selected ordinal at the tick site.
2. Discharge the two comparison sites with `compare_head_first`
   or `register_equal_first`, the selection site with
   `select_exact_return`/`select_any_vertex`, and the deterministic
   tick with `physical_countdown_tick`. Invert padding with
   `padded_block_returns` (or `pad_first_inverse`) and rule out a
   direct halt before any block exits.
3. Apply the already verified symbolic walk equivalence. Then use
   the actual walk in the ordinal survey, counting rounds and final
   test. Blank input/header initialization and the overall
   standard-machine verification are still pending.

Keep the frozen P11 snapshot, manuscript/PDF and other papers
unchanged. The empty-target locking clause remains separately
tracked at #537.
