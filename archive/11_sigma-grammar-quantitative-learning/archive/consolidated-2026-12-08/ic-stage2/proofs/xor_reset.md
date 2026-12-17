# XOR/XNOR with an actual unary reset

**PROVED.** Let \(h\) be an onto two-state observer on a fixed ranked
signature with an actual binary symbol \(F(x,y)=x\oplus y\oplus\delta\)
and an actual unary constant symbol \(R(x)=y_0\). At parameter bound
one and any fixed rule-arity bound \(b\ge2\), there is an exponential
lower bound for characteristic samples and semantic locking sequences
as quantified in Paper 11, even for ordinary subtree DAGs. Neither
symbol can be replaced by an arbitrary term operation by this proof.

First assume a leaf \(a\) has an available anchor
\(D\in\{a,F(a,a)\}\) of value \(x\ne y_0\); take \(D=a\) whenever
possible. Below all formal symbols are those two actual terminal symbols
and this leaf. Set
\[
 Q_0=R(a),\qquad Q_{j+1}=F(Q_j,Q_j).
\]
For \(j\ge1\), \(h(Q_j)=\delta\), and either one-hole frame with fixed
sibling \(Q_j\) induces identity. The compact choice of tags is
\[
 u:Q_1,\qquad b:Q_3,\qquad m:Q_4.
\]
For a binary phase with tag \(Q_j\), either orientation of \(F\) is
allowed independently. Phase \(c\) is just \(R(\Box)\). Append a
single private terminal phase \(m\) to the old sink of the word
parser and encode every path for \(W_n m\) above the anchor \(D\),
where \(W_0=\{u\}\) and
\(W_i=bW_{i-1}W_{i-1}b\cup cW_{i-1}c\). Take \(n\ge1\).

## Parser facts

Use the reversible acyclic stack parser of baseline Lemma
\(\texttt{lem:word-factors}\). Factors with common endpoints
have the same partial maps. Appending the one edge labelled \(m\)
to a new sink preserves forward and backward determinism and that
property: a path ending at the new sink uses the same forced
terminal edge, and a path between old vertices cannot use it.
Every old path factor has no occurrence containing \(m\).
A one-edge path has no distinct alternative between its endpoints.
Closing or \(u\) moves are forced at the source. At an opening,
the other choice retains its different closing marker until it
exposes the old tail; afterwards its stack weight is at most the
old tail's weight, strictly below that of the one-edge target.
The alternative cannot begin with the same edge and return, by
acyclicity. At a logical vertex incoming labels are either \(u\)
alone or a subset of \(\{b,c\}\) (baseline
\(\texttt{lem:physical-parser}\)). Thus every vertex has at most
one incoming **binary** label; this persists at the new sink.
All \(W_n\) words end in \(b\) or \(c\) when \(n\ge1\).
Consequently two successive binary phase tags on a spine never
have heights descending by one: the only possibly adjacent
distinct tags before \(m\) have heights \(1,3\), and a binary
phase immediately preceding \(m\) is \(b\), with height \(3<4\).

## Recognizing roles in cuts

Consider both the downward path to a ground hole, and the
two marked addresses of a rank-one application \(K[Z[t]]\).
A proper spine suffix has one of \(F(D,Q_4),F(Q_4,D)\) at its end.
Neither occurs in a tag: \(Q_4\) is maximal, not the child of
any \(F\)-node in a tag. Neither is a subtree of \(D\).
Thus a proper spine suffix is not a subtree inside any tag or
inside \(D\). The bare \(D\) is never a \(Q_j\), though \(D=a\)
also occurs at tag leaves. At a binary node still on the
spine, following the continuation sees a sibling from
\(\{Q_1,Q_3,Q_4\}\); turning into a tag sees a sibling which
is either a proper spine suffix or \(D\), hence not a tag.
At a cut below \(D=F(a,a)\), the sibling is \(a\);
it is not a retained continuation in this anchor choice
(because \(D\ne a\)). Unary moves until the first deviation
are precisely \(c\) phases.

These observations align the roles of the first hole in any
common outer context \(K\). More explicitly, read its path
from the root. At each binary node while on the spine, the
fixed sibling of tag shape determines a phase and continuation
direction; a fixed proper spine suffix or \(D\) instead
determines a turn. When \(D=F(a,a)\), sibling \(a\) is
unambiguously the anchor entry. A prefix reaching \(D\)
recognizes the accepting parser vertex (it must have read \(m\))
and cannot continue on another spine; if \(D=a\), it has no
proper internal cut. Once off the spine, the only relevant
region is the corresponding fixed finite tag or anchor.
In the case of a turn, the fixed continuation decodes backwards
from the sink; together with the fixed prefix it gives the two
endpoints of the missing phase. One-edge rigidity identifies its
label and hence its entire tag. Thus in shared ground cuts
off the spine the ground fillers are identical. In shared
ground cuts on the spine, a fixed prefix determines the
parser state; a candidate spine suffix uniquely decodes
as a sequence of phases and directions (or the empty suffix at
\(D\)). Backward determinism makes all accepting prefixes for
that suffix end at the same state. Choices of direction are
independent, so the two suffixes have equal distributions.
The shared case with \(D=a\) causes no extra ground
applications for a distinct suffix: \(D\) is the empty parser
suffix, and no proper suffix can start at the accepting sink.
This proves ground substitutability, untyped.

## Rank-one cuts

Every rank-one application can be recorded by \((K,t)\)
with \(K\) a ground outer one-hole context. In a common
application, the two first marks have the same role as above.

**Both marks on the spine.** A pure spine factor is a
word of the tagged binary frames and \(R\) frames. It cannot
turn into a tag or enter a proper anchor child in a different
application, because those fixed siblings would not be phase tags.
A pure factor of length at least two cannot run inside any
tag: two successive \(F\)-siblings there descend by one;
a final \(R\) at an atom is entered via an \(F\)-frame with
sibling \(Q_0\), not a phase tag; and two consecutive \(R\)
steps do not occur in a tag. A pure factor does not run
inside the anchor. Two such long pure factors in a shared
spine application have common parser endpoints, hence equal
distributions; independence of orientations restores the
particular tagged directions of either factor in all
environments. If one of the factors has length zero or one,
its phase path is the only one between its endpoints.
The only nonidentical possibility is a pair of binary mirrors
with the same phase tag. These two mirrors are also equivalent
in every application: on the spine by independence of the
orientation, and in the tag region because a fixed \(Q_j\)
sibling forces plug \(Q_j\) in either direction.

**First mark on the spine and second mark off it.** A factor
turning into a tag has a fixed sibling that is a proper spine
suffix or \(D\). The first such nonphase binary sibling identifies
the turn in any application. It cannot occur within a tag
or in a proper anchor cut: a tag's binary siblings are
\(Q_i\), and if the anchor is binary its sibling is \(a\),
which is not a proper suffix or \(D\). At a whole-tag cut the
retained continuation determines the parser target by backward
reading, and the unique incoming binary label determines the
tag. At a proper cut into that tag the first \(F\)-step
inside it has fixed sibling \(Q_i\) and forces tag height
\(i+1\). This first step must exist since all phase tag heights
are at least one. Following the rest of the path, including
a possible final \(R\) step, forces the plug. A factor reaching
a proper anchor child has the fixed sibling \(a\) at the
anchor in the binary-anchor case, and can only plug \(a\).
Thus all the indicated factors have singleton plug sets,
independently of the outside \(K\).

For a mixed comparison versus a pure factor, the common
plug cannot be a proper spine suffix, by the end marker.
The only possibility is a common plug \(D=a\), which can
also be off the spine. An empty pure operand starts at the
accepting sink; the common first mark then has to be the
same terminal anchor, so a distinct off-spine operand cannot
share the application. A nonempty pure operand ending at
\(D=a\) includes \(m\) as its last frame. Its sibling \(Q_4\)
at that frame cannot occur inside a tag, and its only spine
occurrence is this terminal phase. Its plug set is therefore
also \(\{a\}\). If both factors in a comparison have the
same singleton plug set, their completed ground subtrees share
\(K\); the ground case gives equality for all outer prefixes
and hence for their full rank-one distributions.

**First mark off the spine.** The completed ground subtree
at the first mark is the same in both applications. A proper
anchor descendant is a leaf. In the other cases the subtree
is a \(Q_j\) or \(a\). The common plug fixes path depth
in that subtree, since the subtree sizes along paths through
a \(Q_j\) strictly decrease and the layers have common size.
At depth zero the operands agree. A distinct depth-one pair
must be binary mirrors. If its sibling is a phase tag,
equivalence was proved above. Otherwise it occurs only in
tag regions, where the sibling forces the plug: its sibling
is a \(Q_i\) which is neither a retained continuation at a
turn nor an anchor-entry sibling. At depth at least two a
factor uses either successive descending binary siblings
inside a tag, or a final \(R\)-step at an atom entered through
an \(F\)-frame with sibling \(Q_0\). Such a factor cannot be
pure on the spine by the adjacent-phase and atom arguments.
It cannot turn into a tag from the spine, which would need
a non-tag sibling, or enter the anchor, which would need
sibling \(a\). It can occur only inside the tags, and has
a unique plug. Indeed the last binary step fixes the plug
if it is the final step, and the last \(R\) otherwise fixes
it to \(a\). The singleton-sets argument again gives equal
rank-one distributions.

These cases prove untyped substitutability of the full language
at sorts zero and one. Only the reset-free phase word produces
\(x\), because all binary phases are identity and \(c=R\).
The filtered language contains precisely the words with a
\(c\), and is typed substitutable by the output-fibre lemma.
The ordinary level grammar and its reset-requiring copy have
\(O(n)\) rules of arity at most two, with bounded terminal cost
and ordinary thickness \(O(n)\): orientation alternatives are
fixed rank-one phase choices, layer words are formed by
binary composition, and using \(c\) at all positive layers
gives a linear-size ordinary yield. All removed-fibre trees
have \(3\cdot 2^n-2\) logical nonmarker phases and distinct
subtree sizes at all spine vertices. The output-fibre lemma
forces at least one such tree into each characteristic sample
and semantic lock under the class-wide quantifiers of Paper 11.
Extra ambient terminals do not appear in accepting decompositions
because templates are linear and nondeleting.

## Removing the anchor hypothesis using fresh-root inflation

If every ambient leaf has value \(y_0\) and \(F(y_0,y_0)=y_0\),
ontoness still ensures some positive-arity terminal \(G\) takes
the diagonal tuple \((y_0,\ldots,y_0)\) to \(1-y_0\), by choosing
the root of a minimum-size opposite-valued ground tree. Such a
\(G\) is distinct from \(F\) and \(R\). Apply the proof above on
\(\{F,R,\alpha\}\) with a hypothetical leaf \(\alpha\) of value
\(1-y_0\). The Stage 1 fresh-root inflation lemma replaces each
\(\alpha\) by the actual depth-one tree \(G(a,\ldots,a)\) for
an ambient leaf \(a\), preserving finite typed substitutability
at both sorts, the excluded output fibre, the rule bounds, and
the expanded- and subtree-DAG lower bounds. This introduces no
symbol into the ambient language. Therefore the stated theorem
covers all onto observers with the two **actual** symbols,
irrespective of how they realize their ground values.

## Bounded checks

The companion script exhausts independent orientation choices, all
accepting cuts in sorts zero and one, both output languages, and all
six local interpretations meeting the anchor hypothesis. These
finite checks are separate from the all-level proof. The fresh-root
inflation extension is justified by the prior exact lemma, not by the
finite checks.
