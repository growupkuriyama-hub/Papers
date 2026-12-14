# Checkpoint 248: local-instruction components and the hardness polarity

The target remains the same Paper 13 manuscript. No TeX, PDFs,
Paper 11 files, or standard-complexity result statements changed.

* A terminal packed source has only stuttering successors. The
  branch in `active_source_first` physically rejects a non-idle
  query on ordinals 0 or 1 even when the unused active branch would
  answer true. No source choice count assumption is needed.
* `control_read_first` decodes a saved source state from a physical
  scratch copy and returns its finite tag. Both heads, bank markers,
  and every non-scratch column are preserved.
* `wide_work_patch_first` combines the real embedded bit-reading
  circuit with the physical mask update. It patches the desired
  bit exactly, not merely the abstract work-word number, and preserves
  every column outside its selected layout. Tested real clearing,
  setting and unchanged bits and rejected a wrong expected result.
* `proposition_9_2_of_nonacceptance_compiler` isolates a shorter
  standard closure route. A total physical nonacceptance-to-DFA
  compiler, recognizer preimages under deterministic logspace
  transductions, and deterministic composition suffice. Indeed,
  compose the nonacceptance compiler with the already verified
  DFA-emptiness reduction and take the preimage of the already
  verified physical positive-typing recognizer. This obtains the
  complement recognizer without a second generic counting machine.
  Apply the nonacceptance compiler again to that recognizer for the
  desired polarity. The new theorem does not assume NL=coNL or use
  an axiom for it. Its three explicit implementation premises are
  not yet discharged.

Regressions: physically exercised both terminal ordinals, a live
ordinal, wrong output expectation, control decoding including the
invalid tag, and the wide work patch. The root Lake build, seven
named axiom checks and the frozen snapshots were checked.

Next bounded target: put the live-state unpack, tagged control/input
observation and old-bit read into a shared 128-column local workspace.
Wire the fixed choices of the arbitrary source Program to its real
head/bit update (the existing `wide_checked_heads_trace` handles
both overruns), and compare to the decoded target; then link the
protected result to the already checked clock and terminal guards.
The blank-start bank and all DFA dimensions were closed in checkpoint
247. Keep the necessary metadata as a protected invariant of the
output loop. The independent virtual-input logspace composition must
still be implemented before removing the standard premises.
