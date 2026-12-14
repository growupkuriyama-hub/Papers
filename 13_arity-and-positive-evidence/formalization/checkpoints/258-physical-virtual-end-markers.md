# Checkpoint 258: physical classification of a replay cursor

Manuscript unchanged. The physical symbol routine receives a completed
cursor and a legal virtual input-head position. A guarded finite
calculation returns precisely the same one of four symbol tags as
`readInput`: left end, false, true, right end.

The left-end test precedes all other tests. At a nonzero position,
equality of the requested ordinal to the final count is exactly the
right end; the permitted head range is explicit. Otherwise the
ordinal is interior and the routine selects the actual captured bit.
The returned numeric tag is the only column altered. The supporting
aligned constant loader preserves both head positions, all remaining
columns and both delimiters, with a checked width.

Standalone build, six native cases (including empty left/right,
both actual bits, and a right-end case where the latch was true),
three named axiom checks and all 211 frozen hashes passed. Still
pending: actual replay through upstream instructions and the
downstream composition/preimage loops.
