# Checkpoint 181: decode a payload bit address on the physical bank

Source `86e202a2`. No manuscript changes.

- Two verified physical divisions recover the output row, label,
  and bit within its cell from one numeric payload index.
- Their composition has a real aligned first exit, exact debit,
  all-prefix space bound, and a frame for unrelated registers.
  Each recovered field is proved in range for every valid index.
  The caller supplies the index and the two dimensions, not the
  quotient and remainder.
- Regressions check the first address, a row transition and the
  very last bit on a concrete ten-row, eight-label matrix.

Next: the source job decoder splits the row predecessor and label
into the state/layer pairs, then chooses the actual source calls.
