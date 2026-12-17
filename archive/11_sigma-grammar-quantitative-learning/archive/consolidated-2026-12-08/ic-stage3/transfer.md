# Exact padding interface with a disjoint positive palette

**PROVED.** This extends literal fresh-leaf padding to nonleaf
padding and reused leaves. It is an exact criterion under an
explicit palette hypothesis, not an unrestricted minor transfer.

## Setup

Fix a finite canonically substitutable source tree language \(L\)
at sorts zero and one, on carrier \(A\). For each source terminal
\(f\), choose a distinct actual ambient terminal \(F_f\), ordered
active slots for its old children, and a fixed ground tree
\(P_{f,i}\) in each other slot. Leaves map injectively to leaves.
Fill the active slots recursively to define the injective translation
\(\iota\), also on one-hole contexts. Its operation slices with
the fixed padding values agree with the source observer on all
of \(A\). Write \(M=\iota(L)\).

Require that no positive-rank symbol inside a padding tree is
any of the \(F_f\). Padding leaves may themselves be among the
exterior leaf names, i.e. the images of source leaves. Keep in
the padding library \(\mathcal P\) only trees assigned to slots
of symbols actually occurring in \(L\). A source node and its
image address are called exterior; every node within any pad,
including its root and leaves, is interior. Every hole path
of an outside context fixes this role: its first inactive-slot
step is recognizable by the exterior symbol and slot index.
Thereafter the path is within a prescribed \(P\), at a prescribed
address. If there is no such step it stays exterior. In particular
at any hole of interior role its entire ground filler is forced.

A nonempty one-hole factor has one of three roles in any
application to \(M\): exterior throughout (pure exterior);
starts exterior then takes a padding turn (crossing); starts
interior (pure interior). The same syntax has the same role in
all applications: its first positive-rank symbol decides its
start role by palette, and an exterior-rooted factor's hole path
locates any inactive step. These statements are about factors
having an application; unused contexts impose no constraint.

## The three interface conditions

**G (ground protection).** For every exterior literal leaf name
\(\iota(a)\) occurring in a pad, the source leaf \(a\) shares no
ground accepting outside context in \(L\) with any distinct
equal-typed source object.

**I (simultaneous internal pads).** For any two nonempty
one-hole contexts \(Z,Z'\) over padding terminals with the
same observer map, if they share a marked application inside
some \(P\in\mathcal P\), then for every \(Q\in\mathcal P\)
their distributions in the **singleton** target \(\{Q\}\)
are equal. Here an application inside \(P\) is a pair \((J,t)\)
satisfying \(P=J[Z[t]]\). Check the distributions per named
pad \(Q\), not merely for the union of the library: a fixed
padding site cannot change its prescribed padding tree.
Condition I is a finite test independent of \(L\) except for
the presence of the slot labels.

**X (no mixed multiple-plug collision).** There do not exist:
a repeated literal leaf \(\iota(a)\);
a nonempty source factor \(Z\) having at least two distinct
accepted plugs in \(L\), including \(a\);
an exterior prefix \(K\); and an equal-typed crossing
factor \(W\) such that both \(\iota(Z)\) and \(W\) are accepted
with \((K,\iota(a))\) in \(M\).
The type comparison in this last condition can be computed
from source cuts and padding maps: for any proposed crossing
position, take the source prefix \(C\) from its first mark to
the source node \(f\) whose inactive slot is entered, the
translation \(g\) of \(F_f\) at that slot with all its other
actual inputs fixed, and the context \(J\) inside the
prescribed \(P_{f,i}\) at the marked leaf. The crossing
factor's map is \(h(C)\circ g\circ h(J)\), identifying the
source and ambient carriers. Thus X does not presume that
the two corresponding physical factors have the same
structural role.

## Equivalence and proof

The padded language \(M\) is canonically substitutable at
sorts zero and one **iff** G, I and X hold.

In a shared ground use the outside fixes the role. Interior
ground fillers are forced by the fixed pad and address;
external ground distributions are the translated source
distributions plus any interior uses of the same tree.
An exterior tree can appear inside a pad only if it is a
reused literal leaf, by the disjoint positive palettes.
A comparison of two distinct equal-typed exterior ground
operands sharing an exterior application therefore
succeeds under G, since neither then has an extra interior
use. Conversely any violation of G gives two such operands
sharing an exterior use but differing at a fixed interior
leaf occurrence, so the ground condition fails.

Assume ground substitutability. In a common rank-one
environment \((K,t)\) the first mark's role is fixed.
Two nonempty pure-exterior factors have precisely their
translated source distributions (they cannot begin inside
a pad, nor can their paths take inactive slots); apply
source substitutability. Any crossing factor has a single
possible plug: its syntactically measurable inactive step
identifies one prescribed pad and the suffix of its hole
path identifies one position in that pad. Two crossing
factors sharing a plug have equal distributions, since
equal type gives equal types of the ground completions
under the common \(K\), and their plug sets are that
same singleton. A crossing factor and a pure-interior one
cannot share \(K\). A pure-exterior factor can share with a
crossing factor only at a reused leaf. Under X that pure
factor also has singleton plug set, and the same ground
argument gives equality. A violation of X gives an actual
rank-one counterexample since one factor admits a second
plug and the crossing factor cannot.

For two pure-interior factors, split \(K\) at the first
padding turn into the exterior context to a padding root
and the remainder \(J\) inside its prescribed pad. Thus a
shared use gives a common \((J,t)\) inside some fixed
\(P\). Condition I gives equality for all choices of the
outside padding site and inside application; these are
all their possible uses. Conversely, a violating pair
for I and its two pad environments lift to two actual
padding sites that occur, so give shared and separating
rank-one applications in \(M\). Interior factors cannot
gain additional exterior uses.

Finally consider identity versus a nonempty factor.
If the first mark is interior, its completed subtree
is fixed and a nonempty factor cannot yield the identical
plug at that location by the strict size increase.
At an exterior use versus a pure-exterior factor, a
shared equal-typed source use with the identity would
make the nonempty source factor iterable, contradicting
finiteness. At an exterior use versus a crossing factor,
the shared plug would be a reused leaf \(a\). Its two
ground completions at \(K\) would be \(a\) and a different
larger equal-typed object. The latter is exterior, and
ground substitutability with G forbids this (the literal
leaf has an extra interior use). This exhausts all
comparisons and proves the equivalence.

The same translation on grammar templates preserves
operand arity and parameter bound, and increases terminal
cost and ordinary thickness by at most a fixed factor.
Observer values are unchanged. An excluded fibre remains
excluded by the output-fibre lemma on the padded target;
each old forced tree's distinct subtrees inject into
distinct exterior subtrees. Thus any confirmed expanded-
or subtree-DAG bound transfers.

## Useful specializations and limits

- **PROVED: nonleaf pads with entirely fresh symbols.**
  G and X are vacuous if all padding symbols, including
  leaves, are fresh from exterior symbols. Only finite I
  remains. I holds automatically for any family of unary
  chains: within one chain a shared \((J,t)\) fixes the
  missing unary word by cancellation. It also holds
  untyped for the family of homogeneous perfect trees
  of various heights over one fixed constructor and
  one fixed leaf. At a common value and outer context,
  a common plug fixes the inner depth; the possible
  differences are choices of child position at each
  level, and all these choices have precisely the same
  applications throughout that family.
- **PROVED: repeated leaves with simple independent
  guards.** With G, X holds if every positive source
  factor admitting a repeated leaf as plug has no
  other plug. More generally only factors admitting
  more than one plug need a type check: if these
  factors always induce permutations and each padding
  derivative to the repeated leaf is noninjective,
  then the crossing maps in X cannot match. In
  particular, rank remains noninjective after composing
  a noninjective elementary pad-slot map with fixed
  translations above and inside it.
- **REFUTED: ground protection alone.** Use source
  \(f(x,y)=y\) with \(a=1,b=0\) and
  \(L=\{f(a,b),f(b,b)\}\). Both roots have ground
  distribution consisting of the empty context; \(a\)
  shares a ground context only with \(b\), which has
  different type. At rank one \(f(\Box,b)\) is
  constant zero with plugs \(a,b\); the two right-hole
  factors have identity type and the same
  singleton application at the root with plug \(b\).
  Thus \(L\) is typed substitutable and \(a\) is protected.
  Pad third slot by \(a\) with \(F(x,y,z)=y\).
  Ground substitutability survives, but
  \(F(\Box,b,a)\) and \(F(a,b,\Box)\) of type constant
  zero share \((\Box,a)\), whereas only the former
  accepts at \((\Box,b)\). Hence X is a genuine extra
  requirement, not implied by G or local term-function
  equality of the slices.

The interface does not apply when a pad contains an
exterior constructor of positive rank: then syntactically
the same one-hole factor may have both wholly-interior
and exterior uses. It likewise holds only when each
source-terminal occurrence expands to one exterior
terminal and fixed padding, not to an arbitrary
multi-node tree expression.

- **REFUTED: per-pad singleton tests suffice.** Take fresh
  padding leaves \(p,q\) of the same observed value one and
  fresh padding constructor \(J\) interpreted by AND.
  The two pads \(P_1=J(p,p)\), \(P_2=J(p,q)\) are each
  individually canonically substitutable at sorts zero and one:
  the only two distinct nonempty factors in the first case
  are mirrors with the same application; in the second case
  there is no shared application of the two distinct factors.
  However \(Z=J(p,\Box)\) and \(Z'=J(\Box,p)\) have
  the same type and share \((\Box,p)\) inside \(P_1\);
  only \(Z\) accepts \((\Box,q)\) inside \(P_2\).
  Insert the two pads at inactive slots of a single exterior
  constructor, with unique exterior source target; the same
  comparison lifts to the two physical padding sites and
  violates rank-one substitutability. This forces the
  simultaneous library condition even without reused leaves.

## Application: actual higher-arity NAND/NOR minors

**PROVED.** Suppose an actual ambient terminal \(F\) of any
arity has a NAND or NOR two-input slice when its remaining
arguments are fixed to available ambient literal leaves.
The padding leaves need not be fresh. Then the native
monadic lower bound of the manuscript's minimal binary
theorem transfers to this original signature, including the
ordinary subtree-DAG lower bound. More generally the fixed
siblings can be arbitrary pads over a positive palette
disjoint from \(F\), as long as the pad-library condition I
holds. (For instance, fresh unary-chain pads satisfy I.)

Use the manuscript's NAND code (NOR follows by conjugacy),
restricted to one actual leaf \(a\), with its value zero or
one as appropriate. Let \(P_j\) be the old perfect trees
over that leaf. It is important to use only positive small
heights in the tag pairs. The baseline choice can instead be
made as follows:
\[
 \begin{array}{c|c|c}
 h(a)&\ell_{\mathrm{tag}}&(j_1,j_2,j_3,j_4,j_5)\\\hline
 0&9&(2,4,6,8,1)\\
 1&8&(1,5,3,7,2)
 \end{array}
\]
All \(j\)'s are distinct, strictly below \(\ell_{\mathrm{tag}}\),
and at least one. The required values of the perfect side
children and the anchor are unchanged:
\(h(P_{\ell_{\mathrm{tag}}})=1\); the first four small children
have value zero, the last has value one; and
\(D=P_{\ell_{\mathrm{tag}}+1}\) has value zero.
The baseline phase and cut checks use precisely these
properties together with the strict inequality \(j<\ell_{\mathrm{tag}}\).
For example, in its last mixed-depth comparison the deep
cut still passes a value-zero sibling \(P_{\ell_{\mathrm{tag}}-1}\).
The tags are again the independently allowed variants
\(f(P_{\ell_{\mathrm{tag}}},P_j)\) and its mirror. The
same unfiltered/filtered membership and size arguments apply.

The only exterior leaf that a pad can reuse is \(a\). It is
ground-protected: a shared ground cut admitting that literal
leaf is strictly inside a fixed tag or the fixed anchor,
and the ground-cut check fixes its filler. A whole tag root
or spine suffix cannot be a literal leaf. Thus G holds.

In fact every **positive** old context factor admitting a
literal leaf has a singleton plug set. To see this, separate
the applications listed in the baseline cut lemma:
- A complete spine factor has only spine uses, whose
  plugs contain the anchor. A turn into a whole tag
  admits just that phase's nonperfect mirrors, also
  nonleaves. At a proper tag or anchor cut the baseline
  checks pin the plug, except for the one-edge mirrors
  with a fixed \(P_{\ell_{\mathrm{tag}}}\) sibling.
  Every possible plug of those mirrors is \(P_{\ell_{\mathrm{tag}}}\)
  or one of the positive-height \(P_j\)'s, not \(a\).
- With the first mark strictly inside a perfect region,
  a depth-one factor admitting \(a\) must have fixed
  sibling \(P_0=a\). That sibling cannot be a phase tag,
  a retained continuation, or a tag-root child (all
  tag-root children have positive heights). Every use
  is at \(P_1\) in a perfect region, and again has plug
  \(a\). A deeper perfect factor has singleton plug by
  its final sibling and the exclusion of nonperfect
  regions in the baseline argument. With the first mark
  at a whole tag, every depth-one plug is a nonleaf
  \(P_j\) or a nonleaf \(P_{\ell_{\mathrm{tag}}}\);
  the deeper factors have pinned plugs by the same
  check on the first two sibling heights.
This proves X without any assumption on the actual
map of a padding-slot frame. With literal pads I is
vacuous, and with nonliteral pads it is the stated
independent hypothesis. Apply the interface theorem
to the full target. Apply output-fibre exclusion
to its padded language and filter; in particular no
separate padding test for the filtered sublanguage is
needed. All old spine suffixes remain distinct after
padding. This is a transport of the existing nonaffine
witness even when the original signature has only
one actual leaf and it is reused in every inactive
slot of the higher-arity terminal.

**PROVED, weaker polarized implication application.**
For the manuscript's implication code use its value-zero
leaf \(a\), reflection and state conjugacy as needed.
The literal leaf is again ground-protected by the fixed
proper tag/anchor cut argument. Its phase tags all have
height at least two. The only positive factor admitting
\(a\) and another plug is possibly \(f(\Box,a)\) (or
its reflected version), whose map is negation. Indeed
tag turns have fixed singleton plugs; pure spine plugs
contain the anchor; every deeper perfect-region
factor is excluded from the irregular anchor and has
a fixed plug. The sole depth-one overlap between the
irregular anchor \(f(P_8,a)\) and a proper perfect
region is this factor, with respective plugs \(P_8\)
and \(a\). If every actual padding-slot derivative
leading to the repeated \(a\) is noninjective, X
holds by the permutation separation. Hence this
case transfers through such padding, in particular
through any truly dummy pad slots, with I as above.
No general claim is made about implication pads whose
hole derivatives can be permutations.

### Polarized implication: fresh anchor and exact stubborn cut

**PROVED (fresh anchor).** Use the implication table
\(f(x,y)=\neg x\vee y\); reflection and complementing the
state designations transport the other polarized versions.
Let \(a\) be an actual literal leaf of either value. Suppose a
value-zero source anchor \(D\) is available as either a
distinct literal leaf \(d\ne a\) or a depth-one tree
\(H(a_1,\ldots,a_s)\) over actual literal leaves, with an
actual root \(H\) different from the physical symbol \(F\)
that realizes the binary minor. Use \(H\) only at the anchor
and keep its meaning unchanged. Then the native implication
lower bound transfers through any literal fixed pads,
including repeated source and anchor leaf names. The analogous
claim holds for positive disjoint-palette pads satisfying I.

Use the manuscript's implication phases with all their
positive tag heights. The perfect tag \(P_j(a)\) has value
one when \(j\ge1\), regardless of the value of \(a\).
The anchor \(D\) now has syntax disjoint from the tag
subtrees. Append a private terminal marker
\(R_M=f(P_M,\Box)\) where \(M\) exceeds every other phase
height and their maximum plus one. This marker induces
identity and is possible only as the last spine phase,
because no tag has a proper frame with fixed sibling
\(P_M\), and the anchor has no such \(f\)-frame.
The repeated-delimiter parser extended by the private edge
preserves the common-endpoint distribution and one-edge
rigidity; the old incoming \(b,c\) directions stay opposite.
The new phase only enters the final sink. Appending the
maximal height adds no decreasing-by-one adjacency.

Every proper spine suffix contains \(D\) and no tag does.
Consequently in a ground cut, fixed phase tags distinguish
continuations, a sibling containing \(D\) identifies a
turn, and a path through \(H\) identifies an anchor child
cut if applicable. The fixed flanking parser states
identify the phase at a turn, and thus its whole tag
and proper fillers. Anchor-child fillers are fixed.
The usual forward/backward parser proof gives exterior
spine distributions, with the empty suffix \(D\) occurring
at the terminal sink only. In particular every leaf that
appears in the source is protected: nonanchor leaves are
only off-spine at fixed proper cuts, and a literal anchor
is recognized by the terminal parser state.

For positive context factors, pure spine factors cannot
turn into tags or enter \(H\). A long such factor cannot
be used within a perfect tag (the successive phase
sibling heights never drop by one); a one-edge pure
comparison has the same parser label at a common
application by one-edge rigidity. These are fixed
direction phases, so a same-label comparison is
identical. Inside a perfect tag, a distinct one-edge
mirror pair has different types under implication:
for a value-one sibling the maps are identity and
constant one, and for a value-zero sibling the maps
are negation and constant one. A deeper perfect path
cannot follow successive spine phases, turn into a
tag, or enter an \(H\)-anchor, hence has a fixed plug
determined by its last sibling. Turns from the spine
have fixed plug even without the outside prefix: at a
whole-tag cut the retained continuation gives the
target vertex and the position of the missing child
specifies the appropriate incoming direction, and at a
proper cut the first sibling in the perfect tag fixes
its height. These turn factors cannot occur inside
tags or anchor because they retain \(D\).
Any path through \(H\) has singleton plug as its last
step reaches a fixed literal child (the root \(H\)
only occurs at the anchor). The previous singleton
comparisons therefore follow from ground distribution
equality. If a pure positive operand shares a comparison
with an off-spine operand, the plug cannot contain
\(D\), ruling out a spine/off-spine overlap here.
The identity's common environment cannot have a distinct
positive same-type factor at a terminal or interior
leaf, and otherwise the original empty-path parser
argument applies. This proves sort-one substitutability.

Moreover every nonempty operand admitting a leaf has a
singleton plug set: off-spine factors are fixed in the
preceding analysis (a one-edge perfect factor plugged
by \(a\) has fixed sibling \(a\), absent from phase
tags and from \(H\) paths; no retained continuation
is such a leaf). A positive pure spine factor that
plugs a literal anchor \(d\ne a\) ends in \(R_M\),
so its plug set is \(\{d\}\). For an \(H\)-anchor,
pure spine operands cannot plug a leaf.
Thus G and X hold for **all** reused literal leaves.
With I, transfer the full target and then its fibre
filter. The regular private marker has only fixed cost
and preserves the exponential number of distinct
spine suffixes in the required fibre.

**Exact original-anchor obstruction.** If the only available
anchor is the baseline irregular \(D=f(P_8,a)\) with \(a=0\),
the troublesome reused leaf is precisely \(a\), and the
potentially nonsingleton source factor with this plug
is \(Z=f(\Box,a)\), of type negation. Indeed a positive
pure spine factor always plugs a suffix containing \(D\),
and all tag turns have fixed plugs. In the irregular
anchor a first retained sibling \(P_8\) forces the right
literal child as plug; a first retained sibling \(a\)
with no deeper step is exactly \(Z\), and with a deeper
step has a subsequent height-seven sibling, impossible
in a perfect path beginning with height zero. A proper
perfect-region path of depth at least two is pinned by
its final sibling and cannot mix with the anchor or
spine by the baseline proof. The remaining one-edge
perfect paths with literal plug have fixed sibling \(a\),
and the right-hole one \(f(a,\Box)\) occurs only in the
perfect region (not as the irregular anchor).
This shows that \(Z\) is the only positive old factor
admitting \(a\) and a second plug.

With plug \(a\), \(Z\) necessarily completes \(P_1=f(a,a)\)
off spine. Its common exterior \(K\) fixes this entire
subtree, by ground role alignment; therefore any crossing
competitor at that \((K,a)\) must cut an occurrence of \(a\)
inside a pad of the corresponding inflated \(P_1\) node,
now with both active child values zero. This gives a
necessary and sufficient local X check: at each such
pad slot \(i\), compose its elementary derivative
at these active values with the inside-pad derivative
down to the repeated \(a\); none may be negation.
If some is negation, it yields a shared application at
\(P_1\), while \(Z\)'s other use at the anchor, with plug
\(P_8\), separates it from the singleton crossing factor.
Different literal pad leaves are fresh unless they occur
in the source (here only \(a\)); positive pads over the
disjoint palette need I and the same composed derivative
test for each occurrence of \(a\) inside them.
Truly dummy padding slots always pass X.
An explicit failing ternary realization is
\(F(x,y,z)=(\neg x\vee y)\wedge\neg z\) with pad
\(z=a\): its derivative in the padding slot at
\(x=y=0\) is negation. This **REFUTES** unconditional
padding of the baseline implication witness, not
the existence of a different native lower bound.
