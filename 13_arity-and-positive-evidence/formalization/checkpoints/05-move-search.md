# Checkpoint 05: exact executable search for one decreasing rewrite

The split enumerator covers exactly the pairs of lists that concatenate
to its input. Three nested enumerations recover every ordered triple
of equal, disjoint blocks of the prescribed length, including adjacent
blocks and empty exterior pieces. Each triple gives the two signed
moves. The executable scanner accepts a caller-supplied cut selector
and discards cuts whose spelling is different from the block.

For the set of cuts chosen by the selector at the given block length,
`firstMove_sound` certifies a returned move and
`firstMove_none_iff` certifies that no decreasing move exists when the
scanner returns none. Regressions cover correct left/right ordering,
lack of a third occurrence, and a wrong-spelling selector.

Next: construct an executable selector for legal internal cuts, prove
the bounded-shape lemma for this selector, and implement and meter the
prefix/letter table. This checkpoint does not certify the full
polynomial-time algorithm.
