# Populate a bank from unary fields on the physical input

A field is a run of one bits terminated by a zero. The fixed table
probes the current input symbol before each increment; it moves right
once per one, increments only the designated binary column and
rejects an overflow. The terminating zero advances to the next field.

- `unary_parameter_first_exit` and `compiled_unary_parameter`:
  a valid field adds its value to the column and first exits after
  the zero delimiter.
- `FirstExit.sequential`: two bounded first-exit routines compose;
  the intermediate handoff cannot be mistaken for the final exit.
- `compiled_header`: any fixed list of destination columns is
  loaded from actual input fields. Repeated destinations accumulate.
  Capacity, untouched columns, correct head positions and the
  all-prefix work-space bound are explicit.
- Physical replays cover zero-length fields, multiple fields,
  a repeated destination, a trailing data bit, and rejection controls
  for a truncated field and insufficient width.

Next: initialize the bank from blank, then position the work head
at the first row and the input head at the first data bit before
running this decoder. After that add the header offset to query
addresses. A valid-field specification is not a whole-format
validator. Manuscript and PDFs are unchanged.
