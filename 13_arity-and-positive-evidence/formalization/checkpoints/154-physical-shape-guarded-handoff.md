# Checkpoint 154: physical shape-guarded continuation

Source target `777d73eb`. Proposition 9.2 is not yet fully closed.

- A deterministic callee's returned flag can now gate a compiled
  nondeterministic continuation. The false arm is a genuine
  out-of-range padded control and rejects; it is not a proposed
  side condition. The true arm has the exact prior return tape
  and both real head positions.
- `compiled_blank_shape_guarded` specializes this to the actual blank
  parser and length checker. On any delimited footer, a length
  mismatch prevents entry to any supplied continuation. On a match,
  the actual shape bank (including the dimensions, products and length
  used by the old initializer) is available at the first separator.

Next integrate the gate before the numeric initializer, check positive
dimensions and width in the same bank, and iterate the strict cell
comparison across the entire payload. Use checkpoint 153 for syntax
rejection. The full standard-space closure and physical reduction
output are still open.
