# Checkpoint 201: physical source length verdict

An actual binary program checks the source layout from a blank tape.
It computes the expected raw length as
`n*(m*w)+n+n+m+w+start+4`: the first extra `n` is the final bitmap,
the next is the unary state count, and the four zeros are separators.
The comparison against the literal length is a physical reentrant
equality test. Its flag is false exactly when the parsed payload has
the required length. Both positive and negative returns satisfy the
same preserved register and head bounds. Neither outcome assumes
canonical numeric fields or legal cells.

Regressions use the same two-state header with and without its last
final-state bit. The start range, nonempty alphabet, exact width and
cell sweep remain separate. No manuscript changes.
