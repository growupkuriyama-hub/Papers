# Binary projection with two leaf values

**PROVED.** An onto two-state observer with a binary projection
terminal and two leaf symbols of opposite values has exponential
monadic evidence lower bounds on the original signature for every
fixed rule arity bound at least two. The lower bound holds for both
expanded trees and ordinary subtree DAGs.

Use the projection (f(x,y)=x) (the reverse follows by reflection).
Let (P_j,Q_j) be homogeneous perfect binary trees of height (j)
over (f), with respective leaves (a_0,a_1) of values (0,1).
Use the binary spine construction and parser of baseline §7 with
[
u mapsto f(Box,P_0) f(Box,P_2),qquad
b mapsto f(Box,P_4) f(Box,P_6),qquad
c mapsto f(Q_8,Box),qquad D=P_{10}.
]
The last directions for (b,c) are opposite and all five phase tags
have different heights. Both neutral macros induce identity; the
reset induces constant one. All off-spine trees, including those
inside the anchor, are homogeneous perfect. A proper spine ancestor
of (D) is not perfect, since its spine child has height at least ten
and its other child has height at most eight.

Here are the side checks for baseline Lemma 7.3, including where it
matters that two leaf symbols are used.
1. The anchor is the unique occurrence of (D). Whenever a shared
   ground cut turns into a tag, the retained prefix and suffix fix
   the two parser states surrounding the erased phase, and the
   one-edge rigidity property fixes the phase. Thus the whole tag is
   fixed, including its leaf symbol; its proper cuts are fixed too.
   Any path inside the anchor is fixed.
2. Every phase tag is at an even height. Two consecutive fixed
   siblings of a path inside a homogeneous perfect tree drop by one
   in height, so a spine factor of phase length at least two cannot
   be used wholly off spine. It cannot turn from the spine into a
   tag (the retained continuation would contain (D)), or enter
   the anchor (the first sibling there has height nine). In a shared
   application with first marks on the spine, the common plug
   contains (D) exactly for a spine second mark, in both trees.
3. A turn into a tag retains the full continuation. Reading it
   backwards and using the missing direction identifies the phase,
   by the parser's incoming-label property. At a whole-tag cut this
   fixes the plug. For a proper cut the occurrence in the fixed tag
   also fixes the plug. At an anchor-entry cut a sibling of height
   nine pins the anchor, and the plug is fixed by the subsequent
   address. Thus no varying tag sets are needed.
4. If first marks are off spine, the completed trees are the same
   homogeneous perfect tree by the ground-cut argument. A shared
   plug fixes the cut depth (from the height difference). At depth
   zero the operands are identical. At depth one a distinct pair
   must exchange hole direction. Its sibling is the same ground
   subtree, but left-hole projection induces identity and right-hole
   projection a constant; these types differ. At depth at least
   two no use starts at a proper spine phase: even tag heights rule out staying
   there for two phases, an anchor step begins at height nine rather
   than a phase tag and a tag turn would retain the large spine. A use starting at the
   anchor root itself is also in a homogeneous perfect tree.
   At every off-spine use the final sibling equals the plug, not
   just in height but in its leaf label, because the tree is
   homogeneous perfect. Consequently the plug sets are the same
   singleton and the completions have the same distributions.

These are the four hypotheses of Lemma 7.3. The proof following
it (replace the (W_n) macros in the grammar, take the fibre of
output zero, and apply output-fibre exclusion) yields the result.
All unused ambient symbols are harmless because any accepting
decomposition is physically embedded in one of these trees.
The proof does not cover a projection whose second value is
ground-realized but not named by an ambient leaf.
