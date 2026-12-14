# Checkpoint 126: universal frame of the complete flagged survey

Current manuscript: 0649b246, Proposition 9.2. This closes the
frame needed to call the whole prepared flagged scan from an
outer counting round, with its live counters in read-only columns.

- full_flagged_framed_scan_post constructs the actual returned
  right-sized bank, the exact hit bit and a frame for arbitrary
  columns in the read-only footprint.
- flagged_scan_post_frame_sound carries an arbitrary postcondition
  and preserves this frame through every bounded successful branch.
  In particular P can pin the exact returned configuration. The
  returned bit is always a valid Boolean encoding, not just a bit
  assumption imposed on an existential witness.
- flagged_actual_return_exact combines this universal physical
  first-return soundness with the exact prior cardinality. Thus
  the outer controller can read the exact requested predicate and
  is guaranteed its unrelated bit columns were not altered.
- No fixed command tables were modified. The full standalone build
  and targeted axiom audit passed; frozen external source hashes
  are unchanged. Previously replayed count-only and flagged
  regressions use the exact unchanged code.

Next: use the framed prepared callback at each outer target ordinal.
With a verified exact prior count, compute the next layer's count
by checking each target's predecessor flag. Keep the outer ordinal
and accumulated next count in the certified read-only fields. Meter
the survey and round witnesses with checkpoint 125's return
composition, then iterate all layers and initialize the blank bank.
