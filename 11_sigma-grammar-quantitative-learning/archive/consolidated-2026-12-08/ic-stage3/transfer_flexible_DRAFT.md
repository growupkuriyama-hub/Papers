# Stage 3 draft: not in the audited frontier

**CONJECTURE pending independent proof audit.** Preserve this complete-looking attempt for resumption, not as an established extension of T2.

# Direct flexible tags for the all-leaf XNOR/reset corner

**CONJECTURE (complete proof draft; independent audit pending).** Fix an actual literal leaf \(a\) and a ranked
terminal \(F\) on two states. Write \(x=h(a)\),
\(y=F(x,\ldots,x)\), and suppose \(x\ne y\).
Divide slots into \(N,C\): switching just that input from
\(x\) to \(y\) gives output \(x\) in \(N\), and output
\(y\) in \(C\). Assume \(|N|\ge2,\ C\ne\varnothing\)
and every pair of slots in \(N\), switched together, gives
output \(y\). Then the native exponential lower bound,
including ordinary subtree DAGs, holds at parameter bound
one and any fixed rule-arity bound at least two. The proof
uses only \(F,a\); in particular the inactive slices need
not be independent outside this part of the operation table.

## Code

Write \(\mathcal Q_0=\{F(a,\ldots,a)\}\) and
let \(\mathcal Q_{j+1}\) contain every \(F\)-node with
two distinct positions in \(N\) independently filled by
members of \(\mathcal Q_j\), and all other children equal
to \(a\). These are disjoint families of strictly
increasing, fixed sizes; all have value \(y\).
An \(N\)-pair is relative XNOR (the binary table in the
order \(xx,xy,yx,yy\) is \(y,x,x,y\)). Hence a tagged
phase with hole in any one \(N\) slot, a tag of specified
family \(\mathcal Q_j\) in any other \(N\) slot, and all
other children \(a\), has identity map. The reset phase
\(c\) places its continuation in any \(C\) slot and uses
\(a\) elsewhere; its map is constant \(y\). All choices
of slots and of each tag variant are independent. Use
one tagged phase each for \(u,b\) in the baseline words
\(W_n\), and append a private last tagged marker \(m\).
Use tag heights \(1,3,4\) for \(u,b,m\), respectively
(the only distinct-height adjacency to the last marker
comes from \(b\), and it increases). Anchor at \(a\).
The parser is reversible; prepending and appending
paths with common endpoints gives the baseline
partial-map equalities. A one-edge path between common
endpoints is rigid. There is at most one incoming tagged
label at any target, since the only old competition is
between \(b,c\) and \(c\) is untagged.

The last marker is an \(F\)-node with a single nonleaf
child in family \(\mathcal Q_4\); all its other children
are \(a\). It does not occur inside any tag: every
nonatom tag node has exactly two nonleaf children.
Every proper spine suffix contains this marker and
cannot occur inside a tag.

## Ground cuts

For a common outside context read the path while on
the spine. A fixed child containing the marker is a
retained continuation, so the path turns into either
a tag or a literal side leaf; the continuation slot
(\(N\) or \(C\)) and number of remaining nonleaf tags
identify the turn. Otherwise a tagged continuation
sees exactly one fixed \(\mathcal Q_j\) sibling in a
different \(N\) slot, and a reset continuation is an
all-\(a\) frame with the hole in \(C\). At the final
marker there are two exceptional shapes. An all-\(a\)
frame with hole in \(N\) turns into the marker tag.
A frame with \(\mathcal Q_4\) in an \(N\) sibling
slot may continue or turn to a literal side leaf
(using an unused \(N\) or \(C\) slot), but every
completion at that hole is \(a\): even a continuing
path has reached the parser sink. This ambiguity does
not allow any deeper step or different filler.

As a result a shared ground cut is either in the
same role of the parser or has the same forced
literal filler. Pure spine suffixes have equal parser
prefix distributions at shared accepting contexts by
backward determinism. Proper spine suffixes cannot
gain off-spine uses; the terminal leaf cannot share
a terminal cut with any distinct tree. With a turn
into a tag, the retained continuation and the prefix
recover the missing tagged label, hence the tag
family. Within each \(\mathcal Q_j\) node a child
cut retaining exactly one nonleaf sibling is a
family-child cut, with family determined by the
sibling, and retaining two is a literal padding cut.
The atom contributes literal leaf cuts. A ground
object in any family can be replaced by any other
member without affecting acceptance at those sites
because orientations and both recursive variants
are independent. Two distinct objects sharing such
a context are in the same family, and their full
ground distributions agree: at any accepting site
for either, it is the same family and variant
choice is free. (No family is a proper spine
suffix or the bare anchor.) Thus ground
substitutability holds.

## Factor cuts

In these checks a factor with plug set exactly a
family (or exactly \(\{a\}\)) at its possible sites
admits every plug of that set wherever it is
applicable at all. This follows from the independent
tag/subtag variants and will be checked for each
family-plug role below. For two factors with the
same such plug set sharing an environment, compare
their completions at its plug. Ground distribution
equality gives equality for all outside contexts
at that plug, hence for the full plug set by this
uniformity. A factor with a role-dependent plug
set is handled separately.

**Pure spine factors.** Their frames are tagged
continuations (one nonleaf fixed tag sibling in \(N\),
hole in \(N\)) or all-\(a\) resets (hole in \(C\)).
Any use of these frames on the spine is pure, up to
the benign final marker ambiguity whose plug is
always \(a\). A factor of length at least two cannot
run within a tag: consecutive tagged-frame heights
in a tag descend by one, and reaching an all-\(a\)
atom frame from a prior tag frame requires a fixed
\(\mathcal Q_0\) sibling, not a phase tag. Two atom
frames cannot be consecutive. Nor can a pure frame
turn with a retained marker, or turn at the terminal
marker with all-\(a\) siblings and hole in \(N\).
Thus shared long pure factors have the same
two-sided parser distributions. One-edge pure
comparisons have the same phase (or identical
empty path). A tagged one-edge factor at height
\(j\) is globally interchangeable with every
choice of another \(N\)-direction and another
fixed sibling of family \(\mathcal Q_j\): on
spine by free orientation and tag choice, and in
a tag at a \(\mathcal Q_{j+1}\) node by independent
choices of both family children and both slots.
The marker case has no \(\mathcal Q_5\) uses,
and its plug \(a\) remains fixed on the spine,
including an unused negative slot at its root.
The all-\(a\) reset frames with hole in \(C\) are
likewise globally interchangeable on the spine
and at atoms, where the plug is \(a\).

**Spine start and a side turn.** A turn retaining a
marker cannot be used wholly within a tag. The
first marker-containing sibling locates the turn
in any use. The literal side turns for both
kinds of spine node have singleton plug \(a\).
At a whole-tag turn the fixed continuation recovers
the target parser vertex by backwards reading, and
the unique incoming tagged label pins the family.
At a proper tag cut its first step inside the
tag has a fixed \(\mathcal Q_{j-1}\) sibling
(or two such siblings), so it fixes the family
entered; the subsequent path gives either a
literal plug or a fixed-height family plug, not
a particular member. The selected tag variant
and all substitutions of a member of the latter
family are allowed: the fixed siblings already
give a legal child role and contain no restriction
coupling it to its companion subtree.

At the last marker, a cut into a literal slot
with a fixed \(\mathcal Q_4\) sibling has only
plug \(a\), as above. A turn into the last tag
is an all-\(a\) frame with hole in \(N\).
If it is followed by another step it cannot be
an atom occurrence, since the atom's children
are leaves. If preceded by a step, an inside-tag
occurrence of that same all-leaf frame would
require the preceding frame to have a
\(\mathcal Q_0\) sibling; a preceding pure
phase has no \(\mathcal Q_0\) tag. A preceding
turn would retain a proper marker. Thus a
longer factor with this final-tag turn has the
fixed family plug behavior just described,
with the previous argument covering proper
cuts into the tag as well. The isolated all-\(a\)
\(N\)-frames are the only exception: each
has uses at the atom on \(a\) and at the whole
final tag on \(\mathcal Q_4\). All such frames
have the **same** applications, since all
negative slots are available in both roles.
A shared spine-first application of one of these
isolated frames forces its first mark at the
last phase and its plug in \(\mathcal Q_4\).
Any comparing factor at this \(K\) with that
plug must use exactly the whole-tag turn:
proper tag descendants are smaller, all other
children at this marker are literal, and the
outer parser fixes the last phase. Thus there
is no other type of competitor to this
exceptional family.

A mixed comparison with a pure factor cannot
use a proper spine suffix at a side cut. On
\(a\), any nonempty pure factor coming from
the spine must end at the maximal marker,
has no other plug, and can be compared by
the singleton argument. An empty pure factor
starts at the sink and has no distinct
positive comparison under the same outside
context.

**Tag start.** The first mark's subtree is a
fixed literal or belongs to a fixed
\(\mathcal Q_j\) family in both completions.
At the atom all factors are one-edge or
empty; the \(N\)- and \(C\)-frames have
different maps (negation versus constant)
so their separate global mirror laws suffice.
Inside a larger tag, an isolated frame with
two nonleaf fixed siblings is a lateral
literal-leaf cut and has singleton plug
everywhere: such two siblings not containing
the marker cannot occur in a spine cut. A
one-edge frame with just one nonleaf sibling
gets a same-level family plug. In a shared
off-spine comparison at this plug both
factors have length one: within a fixed
\(\mathcal Q_j\) family that level occurs
at only one depth. Their equivalence is
the tagged one-edge mirror law if the height
is a phase tag, and otherwise follows
from the uniform family argument in tag
regions (no extra spine uses).

A longer factor starting inside a tag is
confined to tag regions. It cannot run
purely along the spine by height descent
and the atom test; an ordinary turn would
retain the marker. The only turn without a
marker that could match is the last
all-\(a\) \(N\)-frame; such a frame is an
atom step inside tags, is necessarily
terminal there, and has the
\(\mathcal Q_0\) predecessor excluded from
the pure spine phases. Thus at every use
of a long factor its last frame fixes a
uniform plug family, or fixes the literal
\(a\). For \(a\), an isolated competitor
at a larger tag root only has singleton
plug \(a\) too (it must be a padding-leaf
turn). The atom law, the family-depth
test, and the uniform plug argument now
cover all common applications, even when
literal leaf cuts have different depths.
This proves typed rank-one substitutability.

The fibre of \(x\) consists precisely of the reset-free
phase word with its independent variants. Every such
tree has exponentially many distinct-size suffixes.
The full grammar has only \(O(n)\) rules: the finitely
many fixed families at heights \(1,3,4\) are independent
of \(n\) and can even be listed as constants; use
the baseline level grammar and split every fixed
concatenation into binary composition. Taking the reset
choice at every positive level gives ordinary thickness
\(O(n)\); the reset-requiring filtered version has the
same bounds. The output-fibre exclusion lemma then
forces a large required positive tree.

### Consequence for all-leaf implication realization

For an all-\(a\) padding realization of the polarized
implication table with \(h(a)=0\), the two active axes
are one member of \(N\) and one member of \(C\)
(after orienting \(\neg x\vee y\)). If no padding-axis
derivative at the all-\(a\) point negates, the exact
interface of [transfer.md](transfer.md) already applies.
Otherwise \(|N|\ge2\). If any pair from \(N\) has
double-switch output zero, that pair has NOR table
and the NAND/NOR transfer of [transfer.md](transfer.md)
applies on the same signature. In the remaining case
the flexible-tag theorem applies. Thus **all** literal
all-\(a\) implication realizations of this form admit a
native lower bound, without an additional anchor name.
Other polarized versions with nonuniform literal pads
are not subsumed by this consequence.
