# Checkpoint 256: virtual-input cursor and affine capacity

Manuscript TeX `423ea732` and PDF `eb465df1` unchanged; no claim of
unconditional closure for Proposition 9.2 yet.

- The cursor of `VirtualInputSpec` consists exactly of an output count
  and one optional bit. Blank and silent steps do not increment; the
  bit is copied only at the specified ordinal. An induction verifies
  equivalence to indexing the emitted prefix, and both end markers
  are handled explicitly (including the empty output).
- Every fixed total deterministic writer has a successful trace of
  length less than its finite configuration count. All successful
  traces have the same output. Therefore the count, both endpoint
  positions, and every intermediate count fit in
  `(2*slope+1)*inputBits N+(q+2*shift+5)` bits. The downstream
  machine's own affine bound in the virtual input length also
  simplifies to an affine bound in the original input.
- The theorem applies to the exact `FixedLogspaceTransducer` used
  by Proposition 9.2, not to a precomputed output supplied as
  an operational input. It is a specification/resource theorem,
  not the physical implementation of a replay.
- Standalone build, warning-as-error cursor regressions (silences,
  two different bits, both end markers, empty output), seven
  named axiom checks and all 211 frozen hashes passed.

Next: realize `Cursor.observe` on the wide bank by an equality
guard, conditional one-bit copy and checked increment. Use the
existing original-tape reader, bit probe, and checked pair of
head moves for actual upstream replay. Add a zero/one/marker
classifier for downstream dispatch. Instantiate the same replay
for downstream recognition and write-only transduction.
