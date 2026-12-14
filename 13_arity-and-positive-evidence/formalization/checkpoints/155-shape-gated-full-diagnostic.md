# Checkpoint 155: the actual shape-gated diagnostic

Source target `777d73eb`; Proposition 9.2 remains partially formalized.

- The continuation behind the verified blank-start shape guard is now
  the actual numeric bank initializer, input rewind, one-cell work-head
  alignment, and fixed full counting-and-sink program.
- `guarded_footer_canonical_test` proves exact bounded acceptance on
  a valid represented table. `guarded_footer_rejects_bad_length`
  rejects a delimited footer with a mismatched payload length for the
  same full diagnostic. The unguarded theorem remains a comparison.
- The regression instantiates a malformed footer with correct
  delimiters and positive dimensions but an empty payload and checks
  the bounded rejection of the actual program.

Next: insert the verified syntax and the remaining dimension/range
checks into that guarded controller. Syntax has a unique real return
when it succeeds (checkpoint 153); shape already gates the suffix.
Validate positive dimensions and width capacity, iterate the verified
strict cell-range check (checkpoint 149), and relate rejected arbitrary
inputs to the semantic decoder. Still separate: uniform physical
space/termination enforcement and the verified output transducer for
the printed Fleischer–Jack reduction.
