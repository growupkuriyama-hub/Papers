# Affine branching with an actual constant branching reset

**PROVED.** On an onto two-state observer, an actual affine operation
\(G\) with at least two essential inputs plus any actual constant
positive-arity operation \(H\), of arity \(s\ge1\), suffice for an
exponential lower bound at parameter bound one, including ordinary
subtree DAGs. This result uses all \(s\) continuation directions
independently at \(H\)-phases. It does not assume that a constant
one-hole map can always be replaced by such a terminal.

First suppose the affine operation is binary \(F\) and use the same
anchor condition, tags \(Q_1,Q_3,Q_4\), and parser \(W_n m\) as
in [xor_reset.md](xor_reset.md). Replace \(Q_0\) by
\(H(a,\ldots,a)\), and replace the logical \(c\)-phase by any of
the \(s\) choices \(H(a,\ldots,a,\Box,a,\ldots,a)\).
All these choices have the same constant value; \(Q_j\) for
\(j\ge1\) still has the diagonal affine value \(\delta\), hence
the \(F\)-phases still induce identity. The direction alternatives
at \(H\) are independent of all other orientations.

Here are the changes to the cut proof. Any spine \(H\)-phase
has one child containing the maximal terminal \(F\)-marker and
all other children equal \(a\). At a path through a spine
\(H\), all fixed siblings \(a\) characterize the continuation;
if the path takes another child, a fixed sibling containing
that marker instead identifies a turn into a leaf. In the
latter use, every application of the operand reaching that leaf
has exactly the plug \(a\), since that nonleaf sibling is fixed
and no tag or anchor contains the marker. Ground role alignment
therefore also holds for these side turns, with identical
ground fillers. Inside \(Q_j\), an \(H\)-atom still occupies
only the terminal step to \(a\); reaching it by a path of
length at least two requires an adjacent fixed sibling \(Q_0\)
at the preceding \(F\)-step, which is not a phase tag.
No ordinary pure spine factor of length at least two can
therefore occur inside a tag (nor in the anchor).

A one-edge pure \(H\) factor may occur either on the spine or
at a tag atom. Its direction variants are equivalent in **all**
uses: they are freely allowed in spine occurrences, and in
tag atoms they all yield the same atom when plugged by \(a\).
This deals with the new comparison between distinct one-edge
\(H\) factors in the first-mark-off-spine case. At a missing
\(F\)-tag there is still at most one incoming \(F\)-label at
the target parser vertex because the competing \(c\)-label is
at an \(H\)-node and \(H\ne F\). A pure factor with the bare
anchor as plug still contains the maximal marker, unless empty.
Thus the other mixed and singleton-plug arguments of the
compact affine proof apply. Reaching an off-spine padding leaf
of \(H\) from the spine is a new singleton-plug case and may be
compared with the cases already shown to have singleton plugs.
Both completed ground operands then share their outside
ground context and the distributions agree. If a positive
pure factor in that mixed comparison shares plug \(a=D\),
its plug set is singleton by the terminal marker. If it is
empty, the common first mark would be the terminal anchor and
the other factor must be empty as well. This proves untyped
substitutability at both sorts for the full target. Type
filtering removes precisely the reset-free fibre.

To replace binary \(F\) by the higher-arity \(G\), follow
[xor_padding.md](xor_padding.md) on the two chosen essential
slots and pad the other slots with the same leaf \(a\).
In that proof the exceptional exterior positive factor
sharing plug \(a\) with potentially nonsingleton plug set
is now one of the one-step \(H\)-directions at the tag atom,
where it completes exactly \(H(a,\ldots,a)\). No \(G\)-padding
operand can complete this fixed ground subtree, because \(G\ne H\).
An \(H\) side turn from the spine has singleton plug set, as
already proved, and introduces no other exception. The padding
proof thus transfers verbatim with this change.

Finally, if every leaf has the reset value and the diagonal
of \(G\) at that value does not change it, use a hypothetical
opposite-valued leaf and a fresh actual terminal \(J\) supplying
a depth-one tree of that value, precisely as in the prior
fresh-root argument. Ontoness supplies \(J\); its diagonal
action shows it is distinct from both \(G\) and \(H\).
The compact grammar construction still has fixed phase cost,
\(O(n)\) rules of arity at most two (a phase direction is
one of a fixed number of terminal templates), and ordinary
thickness \(O(n)\). The required positive trees retain their
exponential number of spine suffixes of distinct sizes.
