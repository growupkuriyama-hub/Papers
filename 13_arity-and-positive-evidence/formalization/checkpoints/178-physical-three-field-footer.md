# Checkpoint 178: stream all three arbitrary unary footer fields

Source `86e202a2`. No manuscript changes.

- `WriterCall` keeps the first exit, output, space and time debit on
  a common trajectory. Its composition and binary translation are
  verified.
- `footer_writer_call` streams the three arbitrary binary-register
  values in order as three delimiter/unary fields on the same bank.
  The proof preserves the input head, bank width, markers, and every
  other column, and clears the three source counters. Zero-valued
  fields still emit their separator.
- Three concrete compiled-binary regressions cover a middle zero,
  all zero, and three nonzero fields. The universal theorem uses
  exact physical call composition, not finite execution.
- Standalone build, three physical regressions, four named axiom
  inspections and all 211 immutable hashes pass.

Next: generate the matrix payload. In particular unwrap the row
and letter ordinals by div/mod, dispatch dead/reset/advance, use
the actual addressed DFA reads, and calculate and emit the cell
bits. Connect the proven footer after the final payload bit.
