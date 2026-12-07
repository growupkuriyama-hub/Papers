# Native expanded lower bound from a literal AND/OR minor

**PROVED.** Suppose an onto two-state observer has literal leaves
\(a,b\) of both values, and a terminal \(F\) of rank \(r\ge2\) with a
binary AND or OR minor on positions \(i,j\), obtained by fixing every
other position to some actual literal leaf (possibly \(a\) or \(b\)).
Then the original signature has the Stage 3 two-leaf AND/OR lower
bound in **expanded** size: for every fixed operand bound \(b_0\ge2\),
\(O(n^2)\) rules, ordinary thickness \(O(n)\), constant rule cost,
and a forced tree of \(\Omega(2^n)\) expanded nodes. This does not
automatically follow from the generic transfer: padding can reuse
either leaf, and its effect in the actual observer may be nonconstant.
The proof is a direct syntactic partial algebra.

Use the auxiliary states and transitions of [the binary
construction](and_lower.md), except that \(E_{0,0},E_{0,1}\)
now denote two atom states rather than literal leaves. Rename the
good and bad leaves so that applying the minor to two good values
gives good, and any bad input gives bad. For every literal leaf
in the source or padding, introduce a distinct syntactic state
\(A_\ell\) realized only by \(\ell\). Fill the two atom roots
by virtual productions \(f(a,a)\to E_{0,0}\) and
\(f(b,b)\to E_{0,1}\). Every displayed virtual \(f\)-rule
(including these) is an actual template rooted at \(F\) with its
two varying children in positions \(i,j\) and its fixed literal
padding in the other positions. It has at most two operands.
There are no rules mixing a literal state with an auxiliary
or active state in the two varying positions.

The resulting bottom-up evaluation is deterministic and strictly
increases the syntactic state order in each varying or padding
child: literal states, then atom/count levels, then \(T\), then
active states. Every elementary frame is a partial injection.
If its hole is in a padded slot, its domain has at most the
one prescribed literal state. In a varying slot the action is
the original syntactic action (once all fixed pads agree).
An atom transition is a singleton in a varying slot because
the other literal child fixes the identical required leaf.
The only frames with more than one domain state are therefore
the original count translations on a complete auxiliary layer.
They lead from an \(E\)-state to an \(E\)-state.

For two positive paths sharing an input and output state, if the
input is literal, both paths start with a singleton transition.
If the input is not literal, no subsequent state is literal,
so neither path can use padding or an atom transition. If output
is still among the auxiliary levels, both paths consist of full
layer translations; the input, output and height difference
fix the domain and total added count. Otherwise both paths
have crossed an equality boundary or an active singleton step.
Compositions are partial injections, hence those two paths have
the same singleton action. No positive path shares a return
with the identity, by the strict order. Consequently the exact
ground and rank-one substitutability proof for the partial
algebra works with arbitrary physical hole positions. In
particular it does not identify the active and padded frame
transformations of \(F\) in the observer.

On the accepted syntax the actual observer agrees with virtual
AND or OR at each converted node. The good fibre remains
a singleton: an all-good atom followed by the perfect binary
skeleton of the old proof, with its prescribed pad leaves.
Bad atom shortcuts and productive auxiliary witnesses stay
\(O(n)\) in expanded size because each virtual terminal
inflates by a fixed factor. The output-fibre lemma forces
the unique good datum, and the binary-skeleton expansion is
exponential. Its ordinary subtree DAG is still polynomial:
each perfect level has one recursively new root, with the same
fixed pads. This proves the claimed scope, without a DAG lower
bound or a reduction from arbitrary nonleaf grounding.
