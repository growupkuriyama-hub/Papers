# Exact neutral-context census (Step 1)
Run `python3 -I census.py --bound 8`. Each gzip file is ordinary
UTF-8 CSV with JSON fields; columns give canonical interpretations,
labelled orbit size, the full positive translation semigroup, the category,
and every non-group idempotent corner's data. In the latter field `counts`
counts contexts of each exact node cost 1 through 8 (hole omitted), and
`p,q` are minimum joint-cost noncommuting witnesses, or `q=null` for
an exactly cyclic fibre. A code is a list of frames `[symbol, hole-child,
sibling-tree]` in root-to-hole order. Ground trees use `[symbol, children]`.
Symbols are indexed with leaves first, unary symbols next, then the binary
symbol. State and child indices start at 0. Resets and anchors include all
eligible z and x, with least-size ground anchors.

**CHECKED-FINITE.** For three states: 4,617 orbits under state renaming,
21 LG, 4,582 non-LG with a neutral code and 14 non-LG cyclic. Keeping the
leaf fixed at 0 while labelling the other two states gives 9,234 (42, 9,164,
28 respectively), consistent with the old 42 LG and 9,192 non-LG. The CSV
orbit sizes instead count all possible leaf values as well (27,702 total).
For two states with one leaf and one binary symbol we recover 8 with fixed
leaf 0 (2 LG, 6 non-LG, all with a neutral code).
In the signatures with multiple terminals of the same arity we additionally
quotient by renaming those terminals, and report the corresponding fully
labelled counts. We do not identify reflection of the ordered children.

**Exact test (not a bounded inference).** Each context is uniquely a word
of elementary frames. Compute the shortest two ground trees in each state
by bottom-up relaxation retaining the best two per state (size, then syntax).
For a parent of either of the two smallest trees, each child is among the
first two of its state: two better alternative children would give two
better parents. This holds also for size ties because lexicographic syntax
order is preserved at a fixed child position. It proves that the relaxation
finds the required trees; it terminates because each ranked pair can only
improve in the well-order of size then finite syntax.

Restrict sibling choices in each frame to these smallest two. The shortest
e-word p exists over this alphabet and needs only smallest siblings; for an
unrestricted word commuting with p the test is membership in r*, where r
is the primitive root of p. Indeed, cancelling common prefixes in pq=qp
repeatedly proves that two nonempty commuting words are powers of one
word; using the shortest period dividing |p| gives r. A word outside r*
either ends at the wrong phase or has a symbol mismatch. A witness can be
made no larger using the restricted alphabet: replace siblings by smallest
ones, except at one distinguished mismatch where one of the smallest two
choices preserves it. If all other frame attributes match the expected frame,
at most one side tree is forbidden. Thus this does not lose a shortest
noncommuting witness. The finite automaton stores the transformation product,
the phase modulo |r| (plus mismatch sink), and whether the word is positive.
Positive frame weights permit Dijkstra to find least costs. The optimum
pair cost is |p|+|q|: in any noncommuting pair one member does not commute
with p (otherwise both are powers of r), so its size is at least |q|.

The separate bounded-count DP uses all ground sibling possibilities through
their exact finite weighted counts, not just the two witnesses. The output
is a lossless count by size and map, not an explicit dump of every tree.
The cyclic category is a property of the whole fibre. It is not a theorem
about evidence complexity.
