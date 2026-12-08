# Exact two-leaf conjunction: obstruction checkpoint

Status: **CONJECTURE** for the desired lower bound on the complete
exactly-two-leaf signature. The arguments below **REFUTE particular
coding routes**, not the T2 lower direction. They concern AND; Boolean
state conjugation and exchange of the leaf values give the OR analogues.

Let \(a\) have value one, \(b\) value zero, and \(f\) be AND. Put
\(P_j=P_j(a)\) for the all-\(a\) perfect height-\(j\) tree. A one-hole
factor is tested under an environment \((K,t)\) by asking whether
\(K[Z[t]]\) is in the language. All contexts in the displayed
counterexamples whose fixed side trees are all-\(a\) induce the identity
on the observer, not just on the plug used in the common application.

## Attempt 1: reuse a perfect good anchor (REFUTED)

Take the split-open/split-close code of stage 1, unchanged except that
the anchor is \(D=P_d\) rather than from a separate atom family. Suppose
the rigid neutral final \(b_-\) frame is \(C=f(\Box,P_B)\), with \(P_B\)
maximal among the good phase tags. Assume all good phases use fixed
homogeneous perfect tags, respecting their specified orientations,
and the all-neutral word at level two is the unique all-\(b\) word.
Orientation variants of the nonrigid phases do not affect the
argument. The all-neutral word has an intermediate \(b_-\) and a last
\(b_-\). Its proper suffixes at positions strictly before the last
phase have height at least \(B+1\), even when \(d<B\).

At the intermediate \(b_-\), fix an accepting prefix \(K_i\) and its
suffix \(T\) of height at least \(B+1\). In any accepted all-good
completion of \(K_i\), the marked address is still on the spine:
any earlier turn into a tag retains a continuation of height at
least \(B+1\), whereas all the retained siblings of \(K_i\) have
height at most \(B\). The all-good logical word is fixed, so the next
phase at this address is the rigid \(b_-\). Consequently
\(K_i[C[T]]\) is accepted and a completion at that address whose
right child is not \(P_B\) is not accepted.

* If \(d<B\), use the last \(b_-\) and fixed prefix \(K_f\). In
  \(f(D,P_B)\) cut either the left branch \(D\), or the occurrence of
  \(D\) reached by going right into \(P_B\) and then down a fixed
  path of length \(B-d\). These factors are \(C\) and
  \(C'=f(D,Z_{B,d})\), with \(Z_{B,d}\) that path's context.
  They share \((K_f,D)\). But \(K_i[C'[T]]\) has right child
  \(Z_{B,d}[T]\) of height greater than \(B\) at the marked
  address, so is rejected whereas \(K_i[C[T]]\) is accepted.
* If \(d=B\), at the last \(b_-\), the two one-edge factors
  \(f(\Box,P_B)\) and \(f(P_B,\Box)\) share \((K_f,P_B)\)
  by equality of the physical completions. At \((K_i,T)\)
  only the former is accepted.
* If \(d>B\), use the same one-edge factors. In an occurrence of
  \(P_{B+1}\) inside the anchor they share the application with
  plug \(P_B\), while \((K_i,T)\) again separates them.

All the missing and present completions have value one. Therefore
adding only reset-containing (value-zero) examples cannot repair these
pairs. This rules out *every* perfect anchor height in this direct
splice, under the stipulated rigid-maximal closing code, already at
level two. It does not rule out a differently structured set of
value-one witnesses.

### Strengthening: arbitrary all-good anchor families in this code (REFUTED)

The same obstruction rules out **any nonempty family of all-good
anchors**, with arbitrary finite shapes and arbitrary mirror variants,
as long as the above perfectly tagged rigid-maximal split-close code
and the fixed neutral phase word are retained. The argument at the
intermediate \(b_-\) does not depend on the anchor shape: before the
last \(b_-\), every continuation includes a node with \(P_B\) as
sibling and thus has height greater than \(B\). Every prior retained
tag has height at most \(B\). In particular the fixed prefix
\(K_i\) identifies the spine position and the forward parser
forces its right child to be \(P_B\). One may choose \(K_i\) from
any orientation variant of a neutral witness.

If some allowed anchor is perfect, the preceding three-height
proof is unchanged: at \(K_f\) there need only be the one shared
application obtained from that anchor, and at \(K_i\) no other
anchor can change the mandated tag. Otherwise take a deepest
nonperfect node inside one occurring anchor. Its children are
two good perfect trees \(P_i,P_j\) with \(i<j\). If \(j>B\),
there is a \(P_{B+1}\) in that anchor, so the mirror
contradiction for \(d>B\) applies verbatim. If \(j\le B\),
the one-step mirrors with fixed sibling \(P_i\) have a common
application at \(P_{i+1}\) inside \(P_j\). Substitutability would
therefore force both orientations of the irregular node at the
same outer address. If this replacement is not itself accepted,
these one-step mirrors already witness failure. Otherwise take an
accepted tree with the orientation \(f(P_i,P_j)\) there.

At that address the factors \(C_j=f(\Box,P_j)\) and
\(C'_j=f(P_i,Z_{j,i})\) share plug \(P_i\), where \(Z_{j,i}\)
is a hole path in \(P_j\) down to \(P_i\). For \(j=B\),
use \((K_i,T)\) as before: \(C_j[T]\) has the required right
tag \(P_B\), while \(C'_j[T]\) does not. For \(j<B\),
take the outer context \(K'\) of an occurrence of \(P_{j+1}\)
**inside** the \(P_B\) tag of the same intermediate \(b_-\).
At plug \(P_j\), \(C_j\) reproduces that perfect subtree.
Inserting \(C'_j[P_j]\) instead changes it: the right child
\(Z_{j,i}[P_j]\) has height \(2j-i>j\), so the complete
right b-close tag is no longer \(P_B\). This is rejected by
the forced right tag at \(K_i\). All comparison terms have
value one throughout. The argument does not assume that
the anchor family is a singleton or that it is mirror-closed.

## Attempt 2: private terminal padding and a synthetic good anchor

**REFUTED (a specific marker repair).** In the finite test, append one
private final frame with a new maximal good perfect tag and allow
either one or both of its two orientations. Use a shorter perfect
anchor, of height one. Both variants fail at level one in the good
fibre, so maximizing the last marker alone is not a sufficient
repair. If this marker has a single orientation, its one-step
turn into the marker tag keeps the fixed short anchor, and that
factor and its mirror already share a common application inside the
large perfect tag. The same marked environment at the terminal
marker does not accept the other orientation. Allowing both
orientations avoids this *specific* witness, not the independent
mixed-role plug comparisons; see the exact finite regression.
A mirrored irregular anchor formed by joining unequal-sized
perfect partners also fails the bounded tests.

**REFUTED (the blanket replacement of good atom names by the
four-leaf comb and perfect modes).** Put \(p=f(a,a)\) and let
\(\mathcal C_4\) be all the mirror variants of the four-leaf comb.
Consider the finite language
\[
 \{f(t,b): t\in\mathcal C_4\}\ \cup\ \{f(b,f(p,p))\}.
\]
The two atom modes are separately visible under their outer
contexts. The factors \(Z=f(p,\Box)\) and
\(Z'=f(a,f(a,\Box))\) share plug \(a\) under
\(K=f(f(\Box,a),b)\): the results are two mirror variants
of the four-leaf comb, behind the first outer context.
At outer context \(K'=f(b,\Box)\) and plug \(p\), \(Z\)
completes to \(f(p,p)\) and is accepted, while \(Z'\)
completes to a four-leaf comb and is rejected. Equal type
therefore does not suffice to lift through these synthetic atom
modes, even with independent mirrors. This is a local counterexample
to the proposed generic transport, not to all leaf encodings.

## Attempt 3: use a syntactically disjoint mixed anchor

**PROVED as a parsing fact, not as evidence hardness.** The stage-1
split-label parser can use the two anchor variants \(f(a,b)\) and
\(f(b,a)\), independently, in place of the third leaf family, and
the entire resulting language is untyped substitutable in sorts 0
and 1. Choose phase-tag heights at least two, with gaps at least two
within each leaf family; retain both orientations at nonrigid phases,
the two opposite rigid closing phases with maximal tags, and the
same fixed homogeneous perfect tags. The reason is as follows.

1. Exactly one mixed height-one anchor occurs in each tree; homogeneous
   perfect tags have none. A marked path following a fixed sibling
   which is a phase tag continues the spine, and retaining a sibling
   containing an anchor marks a turn. An edge with a leaf sibling after
   parsing the terminal anchor is an anchor-interior cut. A common
   ground cut therefore has the same role in both completions.
   The parser argument of stage 1 applies to spine suffixes
   (including the freely chosen orientation of the anchor).
   In a tag cut the flanking parser states fix the phase, hence
   the filler; in the anchor a retained leaf fixes the other leaf.
   This gives ground substitutability.
2. Pure spine factors of length at least two cannot occur
   wholly inside a homogeneous perfect tag. Successive sibling
   heights on a perfect path differ by one and have the same leaf
   family. They also cannot traverse a turn (which would retain a
   mixed anchor), or enter the anchor (with leaf sibling instead
   of a phase tag). Parser partial-map equality handles all
   comparisons of pure factors of length at least two. One-edge
   comparisons of pure factors have the same phase by one-edge
   rigidity. If distinct, they are mirrors of a nonrigid phase,
   which have identical applications both on the spine and in
   homogeneous perfect regions. An empty factor has no distinct
   alternative with the same endpoints. A plug containing an
   anchor cannot be off spine.
3. A turn has a retained mixed suffix on its path, so it can only
   be used as a turn. At a deep tag cut the next sibling determines
   its tag colour and height, at a whole-tag cut the remaining
   suffix and the fixed continuation direction determine the tag
   by the stage-1 parser and opposite rigid closing directions.
   Hence a turning factor always has a singleton plug set.
   A path from a proper spine position into the mixed anchor
   has an ending leaf sibling, immediately following a phase-tag
   sibling of height at least two. Their heights cannot be
   consecutive along a descending perfect path. It can neither
   turn into a homogeneous tag nor be a pure spine factor, so
   every such application reaches the mixed anchor and the
   plug is the other leaf. Two factors with singleton plugs
   are interchangeable whenever they share an application:
   their completions have equal ground distributions by item 1.
4. At the anchor root only one-edge comparisons can descend
   internally. Shared plugs force the same fixed sibling
   and the possible mirrors have globally equal distributions,
   since both D variants and both orientations of perfect
   subtree frames occur. At a proper off-spine first mark,
   item 1 fixes the completed subtree. In a perfect region,
   a common plug fixes the depth. A one-edge mirror pair
   remains interchangeable everywhere: a rigid phase tag never
   occurs as a fixed sibling in a perfect region (it is maximal
   in its family); all other phase mirrors and the anchor
   mirrors are allowed. At depth at least two, the decreasing
   sequence of homogeneous sibling heights excludes spine uses,
   turns and anchor entry, by the arguments above. The last
   sibling forces the plug, and mirrors within a homogeneous
   perfect region do not alter the completion. At an anchor
   child only the identity is possible.

**REFUTED (use the reset status of the hidden spine as the
competitor filter).** Under AND the mixed anchor has value zero,
so *every* complete ground suffix has value zero, independent
of the spine's map. Write \(B_1=b_+uub_-\) and
\(C_1=c_+uc_-\). At level two take prefixes \(p=b_+ B_1\),
\(p'=b_+ C_1\), and suffixes \(s=B_1 b_-\),
\(s'=C_1 b_-\). The lines represent physical phases with any
fixed allowed orientations, ending in a fixed mixed anchor.
Both suffixes are accepted under \(p'\) by the sublanguage
requiring a reset on the spine. Under \(p\) only \(s'\) is
accepted. Their ground types are both zero. Because the mixed
anchor and phase tags identify the paths, no alternate parsing
changes these acceptances. Thus this restriction is not even
ground-substitutable. Using the mixed anchor fixes the geometry
but destroys the observation that distinguishes the suffixes.

## Regression (CHECKED-FINITE)

Run the quick test flag in the script, with the command given below.
The completed quick log is CHECKS.log. The bundled exact checker interns
syntactic trees and contexts, and enumerates all actual cuts (not just
the chosen spine). It compares finite application sets over each
canonical type. A pass checks both ranks 0 and 1. The quick run
checks the separate-anchor and direct perfect-anchor variants at
levels 1 and 2 (height 0 and height 2 at level 2), with all three
full/reset/neutral columns independently. It also checks the marker,
irregular, and mixed variants at level 1. These finite diagnostics
do not replace the paper proofs above.

The positive control uses the baseline's deliberately broken two-tree
AND language, where the checker must accept ground substitutability
and find the sort-one violation. The synthetic-atom witness's exact
incidences are asserted independently. Optional non-quick mode also
tests unlocking both closing orientations, and the flag --census-dir
can point at stage 1's census directory to run its independent checker
with the same generators.
```sh\npython3 -I check_and.py --quick\n```\n