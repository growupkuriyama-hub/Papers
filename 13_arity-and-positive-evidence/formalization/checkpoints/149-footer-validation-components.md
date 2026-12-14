# Checkpoint 149: exact representation validation and two physical gates

Source target `777d73eb`. This supplements the blank-start result of
checkpoint 148. It is not yet an end-to-end validator for arbitrary input.

- The semantic decoder accepts exactly a correctly delimited footer
  with valid dimensions, correct payload length, and an in-range value
  in each cell. A well-shaped payload whose first cell is 3 for three
  states is a negative control. The numeric inverse recovers every bit.
- `compiled_blank_shape_test` checks the length identity via a real
  binary machine from blank, including rejection when that identity
  fails on a delimited footer.
- `physical_cell_range_first` scans the literal selected cell without
  presuming its value is a state, then executes a strict comparison
  against the stored state count. It returns the exact flag, cursor,
  protected columns and an explicit trace debit. The earlier
  dense-prefix readers derive their stronger result by specialization.

Next: connect syntax and dimension failure branches and iterate the
range gate over the full payload. Guard the existing numerical
initializer/diagnostic handoff with those checks, then close the
standard-machine space and emitted reduction interface.
