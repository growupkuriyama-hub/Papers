# Checkpoint 220: physical input boundary for explicit graphs

An explicit (n)-vertex graph is encoded as (n^2) row-major edge
bits followed by (n) final bits and unary fields (n,n,1,s).
The width of the input edge record is always one, independent of
the eventual output DFA width. The canonical graph word has exact
length (n^2+3n+s+5).

The blank physical loader reads those four fields and allocates
the logarithmic work bank on the actual tape. The fixed aligned
query computes an address from the row/letter registers, seeks
the literal edge or final bit, publishes it in the Boolean
register, and restores both heads to the caller coordinates.
It leaves the output counters and other protected caller
registers intact. Literal tests cover a forward edge, its
missing reverse edge, and the distinct final-flag tail.

This is the input side of the first-stage writer. No output
transition table, time-complexity class theorem, or treatment of
malformed explicit graph encodings is asserted at this checkpoint.
