# Checkpoint 185: compute output matrix dimensions on the bank

Source `86e202a2`. No manuscript changes.

Three actual linked phases compute the state and label counts,
both reset-label guards, the last layer, the canonical bit width,
the row stride and the total payload length. The two matrix
products and the bit-length routine use the physical bank; they
are not supplied by the program's caller. The exact first exit
preserves the original input head, both markers and all
non-temporary columns. The positive state count guarantees
that the ordinary width of its square is the canonical width.

Tests check the derived fields at a regular two-letter DFA and the
zero-letter boundary. The theorem assumes sufficient bank capacity;
the source initializer must still provide it from the input length.
