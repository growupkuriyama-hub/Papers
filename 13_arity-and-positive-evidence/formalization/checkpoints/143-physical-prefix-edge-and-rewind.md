# Checkpoint 143: complete local edge oracle and blank-start rewind

Manuscript source `606e14b5`, Proposition 9.2 (still partial).

- The table-prefix interface now passes through the original
  guard-selected table preparation, running-edge branch, decoded
  ordinal branch, and both reserved start/accept branches. All
  four code routes (deny, entry, finish, inner) preserve the
  original caller-register frame and debit.
- `physical_prefix_edge_first` returns exactly the requested
  ordinal edge bit on one longer physical input satisfying
  `DensePrefix`. `compiled_prefix_edge_oracle` gives the actual
  bounded binary-tape run, and `compiled_prefix_edge_then`
  characterizes an arbitrary following computation's acceptance.
  This is a local query, not all rounds of the counting verifier.
  The raw theorem names are preserved by specialization.
- `blank_rewind_first` independently joins the proven blank-start
  numeric initializer to a physical rewind from the footer delimiter.
  It preserves the exact 128-column layout and the original space
  bound, and returns the input head at the actual left marker. It
  still takes positive dimensions and matching payload length as
  hypotheses, not a general malformed-input rejection proof.
- Next: generalize the counting layers to the same physical input.
  Start with `OracleWalkMove`, `OracleSeededWalk`,
  `OracleCountdownTick`, and `OracleWalkDeterministic`. Split the
  actual input length from (nmw) in report/interface definitions;
  retain (nmw) for arithmetic geometry, and pass the same
  `DensePrefix` witness into every edge call. Reuse the abstract
  counting proof and fixed-layer induction; do not recalculate those
  results. Then link the compiled blank-start rewind to the prepared
  prefix verifier and prove the whole binary acceptance and work bound.
  This does not yet handle arbitrary malformed inputs or claim complete
  formalization of Proposition 9.2.
