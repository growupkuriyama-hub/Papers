# Checkpoint 153: exact three-field syntax from blank, on arbitrary input

Source target `777d73eb`. This verifies the syntax phase, not the entire
transition-table validity test or Proposition 9.2.

- `linked_first_exit_inv` inverts a real two-component handoff,
  recovering the first-exit traces of both components. No determinism
  assumption is used in this inversion.
- Every successful unary field return is the rightmost zero with the
  exact counter, cursor, and caller frame (`footer_field_return_frame`).
- The three-field physical reader returns exactly when the input
  contains three distinct zeros in increasing order. This is now
  proved from the actual blank tape as well, on arbitrary finite bit
  strings (`blank_footer_returns_iff_three_zeros`).
- Following work: make the actual shape verdict a branch guard in the
  main blank pipeline, check positive dimensions and register-fit
  conditions and iterate the selected-cell range check over the whole
  payload. Keep the represented-table acceptance proof intact. Then
  complete the standard-space compiler and the printed output reduction.
