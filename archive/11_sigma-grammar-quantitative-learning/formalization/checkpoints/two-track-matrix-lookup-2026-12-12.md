# Nondestructive physical lookup of a row-major matrix entry

The binary program copies a live address to a scratch column,
moves from the return marker into the bank, rewinds the input head,
then seeks with the scratch copy. The original address and all other
columns survive provided the original address is not the scratch
column. The relative location of the starting input head is irrelevant.

- `FirstExit.chain_bounded`: compose an already bounded first exit
  with a bounded caller trace; the handoff is included in the same
  all-prefix bound.
- `compiled_lookup`: exact observation or actual rejection, with only
  the scratch column consumed. Copy, entry move, both handoffs, and
  absolute seek are all physical transitions.
- `compiled_matrix_lookup`: for a row-major bit matrix, if the bank
  holds 1+K*i+j (K columns, zero-based row i and column j), the
  returned data bit is exactly the (i,j) entry. The +1 is the input
  left marker, not a matrix cell. The theorem is uniform in matrix
  dimensions and width; the transition table is fixed in C columns.
- Physical smoke uses positive and negative entries of an asymmetric
  3-by-3 adjacency matrix, starts at different head positions, checks
  that the original index survives, and distinguishes the end marker
  from an address past it.

## Next concrete checkpoint

Compute 1+K*i+j on the actual bank, rather than supply it. Copy j to
an accumulator, increment with an unchanged zero column and incoming
carry, copy i to a temporary counter, and repeatedly add K while
decrementing that counter. Branch only at verified command exits.
Prove the nonwrap condition from the matrix bounds and ensure the
driver never chooses an out-of-range row or column. Then adapt the
indexed counting controller on the graph format, including its
choice alphabet and time/space bounds. No full end-to-end binary
counting theorem yet. Manuscript and PDFs unchanged.
