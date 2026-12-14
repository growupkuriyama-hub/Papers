# Checkpoint 161: one real streaming pass over every payload cell

Manuscript source `e6851d8f`; Proposition 9.2 remains incomplete.

- `CellsFrom` is exactly the row-major presentation of
  `FooterCellsInRange` at zero and count (n m).
- `physical_cell_sweep_first` starts at the actual first bit of its
  interval and checks each literal cell against the state count. It
  consumes exactly its width before the next cell, with no per-cell
  seek. It returns positive if and only if every chosen cell is in
  range. In particular, a cell equal to the state count fails.
- The first physical exit comes with an all-prefix bank bound, a debit
  of at most `((3*w+7)*count+1)*(4*(C*rows)+3)` two-track steps, a
  protected caller frame and exact final input position on success.
- Actual execution regressions include two valid cells, an out-of-range
  second cell, an out-of-range first cell with early failure, and a
  zero-cell pass. The prepared loop does not assume a valid table.

Next: set the count to (n m), seek to the first actual bit, gate
the original numeric suffix with the loop verdict, and clear its four
temporary columns. Also close full rejection for missing separators and
the standard-machine/resource and physical output-transducer interfaces.
