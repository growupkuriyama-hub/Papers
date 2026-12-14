# Checkpoint 125: local outer footprint and charged return interface

This prepares the outer induction for Proposition 9.2 after the
exact prepared flagged scan of checkpoint 124. It does not yet
claim the outgoing scan frame or a whole-scan time bound.

- ReadOnlySurveyCol excludes the edge scratch, mutable walk registers,
  the copied walk goal, and the three writable survey fields.
  SurveyKeeps is transitive and follows from the certified local
  seed, walk, decrement, increment and hit frames. The same bit column
  is preserved, not just its numeric interpretation.
- MeteredPending accounts for real local first-exit lengths and each
  single controller transfer. Its compact Source trace returns at
  the actual accepting instruction; the compiled witness is exactly
  four times the counted virtual length, with an all-prefix bound.
- metered_report_next and metered_report_final reuse independently
  proved Block.Report debits in any padded block dispatcher, retaining
  the real returned tape. No assumed unit-time recursive oracle is used.

The standalone build and targeted axiom checks pass. Fixed physical
programs, manuscript, and Paper 11 sources are unchanged. The earlier
survey regressions still exercise those same programs. An additional
experimental full neighbour-mode VM replay hit its time limit and was
not used as a regression; the quantified neighbour proof is independent.

Next: extend flagged_count_{decrement,increment} and flagged_seed_post
with the local SurveyKeeps fields, and retain the walk frame in the
returned continuation. Thread the composed frame through the existing
full_flagged_scan_post induction and expose it on the result tape.
For time, use MeteredPending and local Block.Report budgets for the
same induction. Then connect one outer round, all layer rounds, the
final check, and blank-start bank initialization.
