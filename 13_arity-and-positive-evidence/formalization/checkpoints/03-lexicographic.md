# Checkpoint 03: lexicographic normalization and local periodicity

The explicit contextual rewriting relation has both orientations of
the spare-copy move and strictly decreases the full word for a
reduction step. Every finite sequence preserves literal length,
per-letter counts, and typed two-hole distributions. If the local
cut is chosen under a product morphism its separate agreement
conditions are equivalent to agreement of the two projections.

Every word has a reachable irreducible: the reachable equal-length
words form a finite set, and a lexicographic minimum has no outgoing
decreasing step. Irreducibility is inherited by factors, using the
equal-length suffix lemma rather than incorrectly appending a suffix
to an arbitrary lexicographic inequality.

For a triple at an irreducible word, the word aQX matches the
infinite repetition of U. At the first alleged mismatch, delaying
by U gives the same earlier letters and the periodic letter at the
mismatch. Applying this twice gives one decreasing direction.
A finite periodic prefix is a whole power followed by a proper
prefix. These statements supply the core local lemma for the
aligned scan in Section 3, not its global constant or runtime.

Next: bound the scan to three visits per equal block (using the
penultimate and last remaining occurrences). Build the fixed
bounded regular codomain; then implement the prefix/letter table
and prove its polynomial time bound separately.
