# Checkpoint 138: physically read all dimensions from a blank start

Stage-4 manuscript `606e14b5`; Proposition 9.2 still partial.

- `actual_left_bit` moves the real input head one position left,
  labels the observed bit by two different return states, and
  changes neither the work head nor its tape.
- `footer_field_first` proves actual tape actions
  while scanning the input from the right: each unary one causes
  an aligned binary increment, and the zero separator ends the
  field. The exact field value is added, all other columns are
  unchanged, and a length-bound plus every-prefix space bound is
  proved. The two-ones smoke test verifies the carry into the high
  bit, stopping at the separator and preserving a third column.
- `footer_spans` proves those scan hypotheses on the three literal
  encoded fields, and `footer_keeps_bit` proves that every raw
  payload bit has its original address on the encoded input.
- `read_footer_fields` links the three real scans. The actual
  final columns 49, 50 and 53 store the cell bit width, alphabet
  size and state count. The input head stops on the first
  separator, immediately after the raw prefix.
- `blank_footer_fields_first` composes the physical dimension
  reader with the blank-start workspace constructor and proves
  its exact first exit and per-prefix tape bound for every validly
  encoded footer representation. The theorem reads integers; it
  does not imply physical validation of table dimensions or
  state values on arbitrary input.

Next: validate the lengths and numeric shape using these actual
columns, compute the remaining values of `DiagnosticColumns.initialColumn`,
and establish the precise raw-table bit oracle on prefix-plus-footer input.
The unchanged payload-address result does not alone justify reading the
physical right end as the virtual end. Verify the corresponding reader
and its space bound, and connect to the prepared fixed verifier. No
article source or PDF changes.
