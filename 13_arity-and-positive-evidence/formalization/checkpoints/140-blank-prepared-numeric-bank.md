# Checkpoint 140: numeric entry bank from a blank tape

Manuscript source `606e14b5`, Proposition 9.2 (still partial).

- `BankPhase.Realizes` records a bounded first exit, physically aligned
  heads and unchanged bank capacity, and an exact effect on every
  register. The composition proof uses real finite-control handoffs;
  no tape copying, virtual arithmetic, or reassignment of the heads is
  assumed.
- The instruction list links copy, increment, decrement, and product-add
  with a physical scratch clear. Each occurrence in the initializer is
  proved in range. `prepare_bank_values` identifies all 128 returned
  values with `DiagnosticColumns.initialColumn`. It proves that the
  actual ordinal codes are 1 and 0 and computes (V=3n^7m^2+2), the layer
  fuel (V-1), the leftmost layer count 1 and the other entry constants.
  The footer scratch columns are cleared along with all arithmetic
  temporaries.
- `blank_prepared_bank_first` connects this to the blank-start
  logarithmic workspace and footer reader. Positive dimensions and
  correct payload length are premises. The input head returns at the
  first footer delimiter, the work head at its aligned left marker.
  The theorem specifies the initial bank, not acceptance of the whole
  diagnostic or rejection on arbitrary bad input.
- The next step is the payload handoff. The direct route is to parameterize
  the raw cell proof by a larger physical input with correct payload
  bits on the prefix. `block_until` already has that form. At the
  last cell the head can end on the footer separator, so an argument
  using entire-tape equality or identifying both physical right-end
  markers is invalid. Subsequent cell calls rewind to the actual left
  marker; make the range and symbolic-read conditions explicit through
  the callers. Include dimension/entry validation (or clearly retain a
  well-formed representation premise), standard-machine composition,
  and whole-language acceptance/cost before recording a complete result.
