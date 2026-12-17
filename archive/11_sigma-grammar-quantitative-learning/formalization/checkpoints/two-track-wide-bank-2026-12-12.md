# Arbitrary-column arithmetic on the physical binary tape

The row-major register bank now supports copy, equality, add, and
subtract at arbitrary source and destination columns. The operands
can be in either order or can coincide; only the destination changes.
The fixed finite table holds the column cursor, two operand bits and
the carry, borrow or mismatch flag. No tape address occurs in its
control.

- `row_replay`: read both operands, locate the destination on the
  return pass, and advance to the next row in at most 3C steps
  (C columns).
- `compiled_bank_op`: for W rows, the binary operation uses at most
  16CW+8 steps, reports the flag, preserves both delimiters, restores
  the work head to the left delimiter, keeps the input head unchanged,
  and bounds every intermediate physical head position.
- `other_column`, `eval_destination`, `add_value` and
  `subtract_value` identify the exact mathematical results, not just
  successful finite traces. Regression covers both operand orders,
  aliasing, carry and borrow, and zero width.

Next: reserve an unchanged zero column and use subtract with incoming
borrow to consume a bank address with one input-head move per unit.
Compose the bounded exit with the next command; then connect the
transition-table format and the indexed counting rules. The full
counting verifier is not yet a single physical binary program. No
manuscript or PDF changes.
