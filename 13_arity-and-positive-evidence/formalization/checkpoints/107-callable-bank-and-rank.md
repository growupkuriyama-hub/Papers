# Checkpoint 107: callable blank initializer and exact ordinal repacking

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- The widened length initializer has a true first-exit interface. The
  three intermediate microsteps of each widening packet cannot signal
  a return. It links to a fixed-width advance over the left delimiter
  row, and returns on the first column of the actual blank-start
  register bank without altering its contents. The end-to-end physical
  trace uses the same logarithmic bound as the initializer.
- A fixed physical Horner routine computes the three mixed-radix
  products for the source configuration. No field is supplied via
  finite control. Given the eight prepared columns and sufficient
  width, the result in the last column is literally `activeRank`,
  with explicit execution length and an all-prefix tape bound.
- Full binary replays cover empty and nonempty initialization and
  several bank widths, as well as a nonzero mixed-radix input, zero
  fields, and a deliberately wrong expected packed value.
- Next: feed the numeric field and original-input observation into
  the dynamic source dispatcher, link the resulting fields to the
  repacker, and compose the virtual-edge and counting interfaces.
  These new programs are independently callable; the full diagnostic
  is not yet a single blank-start physical program.

Verification: standalone build, 104 executable regression files, and
1,489 axiom inspections passed; no warnings or placeholders.
