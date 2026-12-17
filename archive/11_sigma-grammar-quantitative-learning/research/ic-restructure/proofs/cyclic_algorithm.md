# Exact polynomial-time recognition of the cyclicity boundary

**PROVED.** The three-way syntax-labelled pair-graph test can be
implemented in polynomial time in the total explicit operation
table size; no large ground realizer need be written down.

For each state, maintain a count in \(\{0,1,2\}\), with 2 meaning
“at least two distinct ground trees.” Starting with all zeros,
synchronously count all rooted trees produced by one terminal
using child counts from the previous iteration, taking sums and
products truncated at 2. The grammar underlying this computation
has one state per observer value and one distinct production per
terminal and input-state tuple; two such productions cannot
generate the same tree because observation is deterministic.
By height induction the \(i\)-th vector counts trees of height
less than \(i\) up to truncation. Its coordinates are monotone, and
a change increases their sum by at least one, so a fixed point is
reached after at most \(2|A|+1\) iterations. Counting takes at most
polynomial time by scanning the explicit tables and multiplying
bounded counts.

For each terminal/input hole/tuple of sibling states, compute its
basic translation. Retain one labelled edge family by default,
and two indexed identical-map copies if any sibling state has
count 2. Different basic-frame specifications give distinct syntactic
labels. Capping at two per specification cannot remove a pair of
competing outgoing internal labels at any vertex. For two identical
labels there is never more than one image at a given vertex;
multiplicity at least two is all the criterion needs. Therefore
this succinct labelled graph has the same mergeability, SCCs
and mergeable branching criterion as the actual concrete-frame
graph. There are at most twice
\(\sum_{f:\,\mathrm{arity}(f)>0}
\mathrm{arity}(f)|A|^{\mathrm{arity}(f)-1}\)
frame specifications, and at most \(|A|^2\) ordered pair vertices.
Linear-time graph traversal for reachability and SCCs yields the
stated polynomial bound. This concerns recognition of the syntax
condition; it does not decide the open monadic evidence conjecture.
