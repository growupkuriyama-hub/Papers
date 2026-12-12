# Checkpoint 06: a complete executable single-move oracle

The cut selector enumerates pairs of distinct interior positions in
their increasing order. A successful pair has equal letters and equal
positive prefix and suffix types. The existing cut proof supplies
the corresponding factorization with genuine positive left and right
sides. The pigeonhole lemma proves that the executable selector
succeeds on every block of manuscript length.

The arbitrary-offset move scan now uses that selector directly.
`selectedMove_sound` gives an elementary decreasing step on success.
`selectedMove_none_shape` connects failure to the same power-piece
bound in the manuscript for this specific, computably selected family
of cuts. The bounding argument is parametric in the cut cover, so it
is not restricted to the earlier noncomputable representative.
The smoke test exercises a successful decrease and missing-third-copy
control using the selector, not a hard-coded assumed cut.

Next, implement and prove the prefix/last-letter normalization table.
An entry at length j may normalize the prefix after a move using only
entries for shorter lengths. The states in a single entry are distinct
by lexicographic decrease and lie in the product of the irreducible
prefixes at length j-1 and the letter set. The existing bounded
codomain count applies to those prefixes and provides polynomial
fuel. Meter the search and table operations separately; the verified
oracle in this checkpoint is not a verified time bound.
