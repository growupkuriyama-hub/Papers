# Checkpoint 141: read the literal table as a prefix

Manuscript source `606e14b5`, Proposition 9.2 (still partial).

- `DensePrefix` states that the dense table fits on the actual longer
  input and specifies every bit at its original numeric cell address.
  It does not identify the physical right marker with the table end.
- `footer_dense_prefix` constructs this interface on a footer tape
  with the raw payload. The new interface retains the payload-agreement
  premise rather than assuming that an arbitrary well-sized payload is
  a valid table of the supplied dimensions.
- `dense_prefix_cell_first` and `physical_prefix_cell_lookup_first`
  use the actual physical input throughout. The seek rewinds to the
  real left marker, reads only an addressed table cell, and can end
  at the first footer delimiter after reading the last data bit.
  Exact numeric result, preservation of the non-scratch registers,
  all-prefix tape bound and the exact final input position are proved.
  The previous raw-cell theorems are still available, now as
  specializations; the executable program did not change.
- The regression starts at the real right marker and reads the
  final data cell on a deliberately longer tape. It checks that the
  input head ends on the first delimiter, whose observed symbol is a
  zero bit, not `rightEnd`.

Next: generalize `wide_indexed_cell_first` (both address multiplications
already accept arbitrary input) using the new cell theorem, then follow
the `PhysicalWideRepeatCell` and `PhysicalWidePairStep` path through
`PhysicalPairMatch`, `PhysicalLetterOracle` and the scan, until the
edge oracle and the prepared counting driver share the longer
physical input. The raw reader must not be identified with the full
footer tape via an equality of lengths. The pointer at the blank
initializer exit is at the first delimiter; a final program can use
a physically verified rewind to its prepared start. Arbitrary
malformed syntax, dimension/entry checks, full blank-to-acceptance
composition, and whole-language closure are still outstanding.
