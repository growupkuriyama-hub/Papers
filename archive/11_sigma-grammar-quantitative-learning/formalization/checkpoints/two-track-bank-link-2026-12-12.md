# Bounded acceptance after blank-to-bank initialization

The aligned first-exit predicate is transported through each row
compiler. An intermediate phase cannot trigger the handoff, even if
the underlying source action attempted an invalid movement.

- `FirstExit_widen` and `first_exit_widenN` put the exit exactly at the
  final packet position of the final source execution, not at a
  padded exit trace or a partially written row.
- `with_bank_accepts_iff` is an exact bounded equivalence for an
  arbitrary fixed caller with nonempty finite choices. All initializer
  choices are ignored, its first exit is unique, and there is no
  acceptance before that exit. The caller begins with the expanded
  bank, the input head at the right marker and the work head at zero.
  The stated space bound includes all physical initialization phases.
- The physical regression makes a nondeterministic caller traverse
  the four marker copies, read the first bit of the length column,
  and check the adjacent scratch column is zero. Empty input, even
  length, and the wrong caller choice are negative controls.

## Next checkpoint

Implement reusable wide-row commands on the existing row layout.
Cache one row in finite control (number of columns is fixed), update
only the chosen destination, and prove the per-row operation and
caller-stable exit. Alternatively use the verified two-column ALU
for a first end-to-end copy regression. Next compile table lookup:
derive addresses from physical counters, apply absolute head seek,
and prove its guard preserves every live ordinal. Connect to
`CountingUniformController`, rechecking choice preservation and
the per-prefix logarithmic bound. The end-to-end complement verifier
is not yet proved for general binary inputs.

Paper-specific numbered results remain covered. No changes to
manuscripts, PDFs, or any other paper.
