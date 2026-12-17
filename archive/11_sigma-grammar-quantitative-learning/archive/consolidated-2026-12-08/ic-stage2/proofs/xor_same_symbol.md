# One affine terminal supplying its own reset

**PROVED.** Suppose an onto two-state observer contains an actual
affine terminal
\[
 G(x_1,\ldots,x_r)=\delta+\sum_{i\in I}x_i\pmod 2
\]
with \(2\le t=|I|<r\), the original signature admits exponential
monadic evidence lower bounds, including ordinary subtree DAGs,
for every fixed operand-arity bound at least two. This covers a
single actual operation providing both the affine combining phases
and the reset. No replacement by two differently named terminals
is needed.

## Code

Call slots in \(I\) essential and all others dummy. Fix a literal
leaf \(a\), put \(B=G(a,\ldots,a)\), and let \(y=h(B)\).
Choose a ground anchor \(D\) of value \(x=1-y\) as follows:
if \(h(a)\ne y\), take \(D=a\); if an opposite-valued literal
leaf \(b\) exists, take \(D=b\). In the remaining case all
literal leaves have value \(y\) and \(G(y,\ldots,y)=y\).
Ontoness gives a different actual terminal \(H\ne G\) with
\(h(H(a,\ldots,a))=1-y\): use the root of a smallest
opposite-valued ground tree, whose proper children all have
value \(y\). Take \(D=H(a,\ldots,a)\). Thus any anchor
other than \(a\) is disjoint from the tags' subtrees and,
if it has proper children, has a distinct root and only
literal \(a\) children.

The reset letter \(c\) replaces any one dummy argument of \(B\)
by the continuation. All such actions have constant value \(y\).
Put \(Q_0=B\). Obtain \(Q_{j+1}\) by putting \(Q_j\) in all
\(t\) essential slots and \(a\) in all dummy slots. A tagged
phase with tag \(Q_j\) (\(j\ge1\)) has continuation in any one
essential slot, \(Q_j\) in all other essential slots, and \(a\)
in all dummy slots. These direction choices are independent.
The phase transformation is the same permutation \(g\)
at every \(j\ge1\): if \(t\) is even then \(h(Q_j)=\delta\)
and \(g=\mathrm{id}\); if \(t\) is odd then it is \(z\mapsto
z+\delta\). Write \(d\in\{1,2\}\) for its order.
Use \(d\) distinct physical phases each for \(u,b\) in \(W_n\),
with \(c\) a single phase; append \(d\) new distinct private
terminal marker phases. Every binary tag height is positive,
distinct from the others, and separated by at least two.
Give the terminal marker's last phase the largest height.
When \(d=1\) it is also possible to use tag heights \(1,3,4\)
for \(u,b,m\) because \(W_n\) ends in \(b\) or \(c\)
and no descending-by-one adjacency occurs. The anchor is \(D\).

The logical stack parser, its subdivision, and the terminal
private chain retain the common-endpoint partial-map property
as in [xor_reset.md](xor_reset.md). A one-phase path is forced
between its endpoints, and at each target at most one
incoming **tagged** label is possible (the only old possible
competition is \(b,c\), and \(c\) has no tag). All tags have
size growing strictly with height and contain none of the
terminal maximal marker subtrees. Each proper spine suffix
contains such a marker subtree (any choice of last direction).
At the last phase the continuation is \(D\),
not one of the \(Q_j\).

## Ground cuts

Here and below a **turn** means departing from the spine into a
side child, not a chosen direction on the spine. In a shared
outer context, follow the hole path from the root.
A tagged phase continuing on the spine has \(t-1\) equal
nonleaf tag siblings at essential slots and its hole is
essential. A reset continuation is a dummy hole with the
all-leaf complement of \(B\). A turn before the end marker
retains a proper suffix containing that marker as a sibling.
Its sibling slot distinguishes tagged phases (essential)
from reset phases (dummy). A turn at the last tagged phase
retains the anchor \(D\) instead. It has either
an essential hole with exactly \(t-2\) nonleaf tags in its
other essential slots, or a dummy hole with \(t-1\) such
tags. Neither is a shape of a continuing step (even at
\(t=2\) a no-tag essential frame cannot be a continuing
reset). The roles therefore align. On-spine cuts give
identical distributions by parser reversibility, including
the singleton terminal suffix \(D\), which cannot share an
environment with another suffix by prefix freeness. At a
side turn of \(c\) the plug is the prescribed leaf in the
given child position of \(B\). At a turn into a dummy
child of a tagged phase it is \(a\). At a tag turn the
prefix and retained continuation fix the parser endpoints,
identifying the missing label by one-edge rigidity, hence
the entire tag and every proper filler within it. If the path
enters a proper child of \(D\), the distinct terminal \(H\)
fixes the anchor entry and its filler \(a\). This
proves ground substitutability; any first mark off spine
even has a uniquely determined complete subtree under its
given outside context.

## Context cuts

For shared \((K,t_0)\) the first mark's role aligns as above.

**Both first marks on spine, both endpoints on spine.**
A pure spine factor is composed of the actual continuing
frames (essential hole with \(t-1\) copies of a phase tag,
or dummy hole with prescribed leaf siblings). It cannot turn
into a side child (the turn frames identified above are
disjoint). It cannot enter a proper anchor child (that requires \(H\)).
A pure factor of length at least two cannot run
inside a tag. Adjacent tag levels decrease by one there,
whereas no two successive pure tagged phases have such a
decrease; the only possible transition to a reset-shaped
atom frame requires the previous tag \(Q_0\), not an allowed
phase tag. No two reset-shaped frames occur consecutively
inside a tag. The parser therefore gives equality of
distributions of two shared long pure factors. By one-edge
rigidity a shared one-edge pair has the same label. For a
tagged label all essential directions have the same
distributions: they are all allowed on the spine and
interchangeable at the root of \(Q_{j+1}\) where any of those
directions exists (all essential children there are \(Q_j\)).
For \(c\), all its dummy directions are interchangeable on
the spine and at \(B\) with plug \(a\). Empty paths are
unique between their endpoints.

**First mark on spine, at least one endpoint off spine.**
A turn retaining a proper suffix can only occur on spine,
and the first fixed sibling containing the marker uniquely
identifies that turn. A turn into a reset side leaf or a
neutral dummy padding side leaf fixes the plug. A turn
into the tag of a tagged phase also fixes the tag:
at a whole-tag cut the retained suffix determines the target
parser state by backward reading (at the last marker it is
the accepting sink). Its unique incoming tagged label
determines the removed tag. If the cut proceeds into a
tag, its first step inside the tag shows its height via
one fixed \(Q_{j-1}\) sibling (any essential or dummy slot
leaves at least one such sibling), and the rest fixes the
plug, possibly a padding or atom leaf.

For turns at the last phase with no retained proper suffix,
the following shape analysis supplies the missing recognition.
A dummy turn there fixes \(D\) among the
essential slots and \(t-1\) equal nonleaf tags; a dummy
turn inside a tag would instead have all its \(t\) essential
siblings equal nonleaf copies, or all leaves at \(B\).
If \(t\ge3\), an essential turn at the last phase retains
\(D\) amongst \(t-2\) nonleaf tag siblings, whereas all
essential-hole frames in tags have either \(t-1\) identical
nonleaf siblings or all leaves. Thus neither kind can be a
tag-interior frame, and the last-turn plug analysis applies
in all uses. The same conclusion holds at \(t=2\) if
\(D\ne a\): the fixed \(D\) sibling is absent in tags.
If \(t=2,D=a\), the essential last turn has all siblings
equal to \(a\). This
frame can occur as the essential frame of \(B\), where it
ends in \(a\); otherwise it occurs only at the last-phase
turn, with plug the maximal tag. A factor with steps after
this frame cannot use it in \(B\), since no steps follow
from a leaf. A longer factor ending at this frame cannot
run inside tags and also use it as the last-phase turn:
its immediate predecessor in a tag would use sibling
\(Q_0\), never a pure spine phase tag, and if starting on
the spine and previously turning it would have a fixed
marker-containing sibling. Thus the sole exception to
singleton plug sets here is the isolated one-edge last
essential turn at \(t=2,D=a\). It has two essential mirrors.
Both mirrors have the same applications (interchangeable
at \(B\) and at the last phase), and in a shared spine-first
application with this turn its plug is \(Q_{\max}\). The
first mark is the state of the final marker edge; the
same outside prefix forces this phase next. No distinct
multi-edge factor can share the application: no proper
subtree of its \(Q_{\max}\) tag is \(Q_{\max}\), and the
other children are \(a\). This deals with the exception.

A factor entering a proper \(H\)-anchor child has a fixed
\(H\) frame on its hole path, can only be used at that
anchor entry, and has singleton plug \(a\).

In the remaining comparisons, a proper spine plug
would contain the marker and cannot occur off spine.
The only possible mixed spine/off-spine plug is \(D=a\)
(since otherwise \(D\) is absent off spine), and
a nonempty pure factor reaching that plug on spine must
end with the unique maximal marker phase. The pure
operand therefore has singleton plug \(a\) (no tag has
that maximal sibling in a proper frame). An empty factor
with that plug starts at the terminal sink and cannot
share with a nonempty operand. Two factors of the same
singleton plug set have equal distributions because the
ground distributions of their completions at \(t_0\)
agree by the common outer context.

**Both first marks off spine.** The completed subtree at
the first mark is the same. A proper anchor child is a
literal leaf and admits no positive operand. Within a \(Q_j\),
proper \(Q\)-levels are strictly descending and a plug \(Q_i\)
determines depth. Literal leaf \(a\) can occur at staggered
depths via dummy positions and in the atom. Thus use the
following length and plug analysis without assuming equal
depth for leaf plugs. Any
factor going off a regular essential path to a dummy
padding leaf has a final frame with all \(t\) essential
siblings \(Q_i\); its plugs are always \(a\), as no
spine-cut frame has that shape. An atom terminal frame
has an exclusively leaf plug at \(B\) unless it is one
of the \(c\)-mirrors, or the \(t=2\) essential last-turn
mirrors. A factor of length at least two that uses an
atom frame inside the tag has a preceding \(Q_0\)
sibling, so it cannot acquire an earlier pure-spine use
of that final frame. Nor can it acquire a tag-turn use
from the spine: a turn retaining the marker cannot
match its tag siblings; a last-phase turn with an
anchor continuation and \(1\le t-2\) tags
cannot match a tag path; when \(t=2,D=a\) the last essential
turn is an all-leaf frame and must be the final step
of any inside-tag occurrence. The \(Q_0\) predecessor
rules out the latter ambiguity. Thus all long factors
are confined to tag regions; their last sibling level
(or final dummy pad or atom position) determines a
singleton plug. An isolated one-edge essential factor
having a \(Q_i\) sibling always has plug \(Q_i\) in
a tag, and no comparison sharing this plug can be
a different length: that plug appears only at one
depth within the fixed \(Q_j\). The only comparisons
with a non-singleton one-edge plug set remain at \(B\)
(where a longer factor is impossible) or between two
one-edge factors with a fixed phase sibling. At \(B\)
essential directions are permutations, dummy directions
are constants, and those cannot be compared at equal
type. All essential atom frames have only atom uses
unless \(t=2,D=a\), the special mirrors handled above.
Dummy directions are the interchangeable \(c\)-mirrors.
This verifies the singleton comparisons and all
equal-typed nonsingleton comparisons, proving typed
rank-one substitutability.

Every nonreset macro induces identity, so the reset-free
word is precisely the fibre of \(x\), regardless of its
orientation choices. Its deletion preserves typed
substitutability. The grammar bounds and the forceful
fibre argument are as in the compact affine proof.
Each required tree retains all exponentially many
distinct-size spine suffixes.

