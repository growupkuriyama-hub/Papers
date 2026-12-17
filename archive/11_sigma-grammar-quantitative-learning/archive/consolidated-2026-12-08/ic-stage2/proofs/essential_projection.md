# Native lower bounds for essential projections of arbitrary arity

**PROVED.** Let an onto two-state observer have a terminal \(F\) of
rank \(r\ge2\) whose operation is \(x_i\) or \(1-x_i\) for one
coordinate \(i\). On the original signature, with parameter bound
one and any fixed rule arity bound \(b\ge2\), there are
canonically substitutable target/filter pairs with \(O(n)\) rules,
bounded template costs and ordinary thickness \(O(n)\), forcing
a tree of \(\Omega(2^n)\) ordinary subtree-DAG nodes in the
characteristic sample or semantic lock, with the baseline
operator/learner quantifiers. No additional leaf names are needed.

## Objects and parser

Write \(P_j\) for the perfect \(r\)-ary \(F\)-tree of height \(j\)
over an actual leaf \(a\) of value \(x\). Thus \(P_0=a\). In the
projection case let \(B\) have value \(1-x\). Take \(B\) to be an
actual leaf if one exists; otherwise all leaves have value \(x\).
A smallest tree of value \(1-x\) then has a root \(G\ne F\) with
all its children of value \(x\); replace them by \(a\), obtaining
\(B=G(a,\ldots,a)\) of height one. Let \(Q_j\) be the perfect
\(r\)-ary \(F\)-skeleton of height \(j\) over \(B\), of ordinary
height \(j+\mathrm{ht}(B)\). All \(Q_j\) have value \(1-x\).

A phase fills every noncontinuation child of \(F\) with the same
tag. For projection, \(u\) and \(b\) have one phase each, with
continuation at \(i\) and tags \(P_0,P_2\). The \(c\)-phase
allows any continuation direction distinct from \(i\); its tag
is the \(Q_j\) of ordinary height \(4\). Use anchor \(D=P_6\).
For negated projection, the phase lists of \(u,b\) are respectively
tags \(P_0,P_2\) and \(P_4,P_6\), all with continuation \(i\).
The \(c\)-phase has tag \(P_8\) and any continuation distinct
from \(i\). Use anchor \(D=P_{10}\). The two neutral macros are
identity in both constructions, while \(c\) is constant \(1-x\).
The negated projection statement holds with any leaf \(a\).

Use all words \(W_n\) of the baseline delimiter language for
\(n\ge1\), all independent permitted choices of continuation at
each phase, and attach \(D\). Subdivision of the reversible stack
graph by private phase vertices gives the standard deterministic,
backward-deterministic acyclic phase parser. Two phase paths with
common endpoints have equal partial maps; a one-edge path has no
different path sharing those endpoints. These facts are the
word/phase facts of baseline §7, independent of the arity of
the physical tree. At a vertex the incoming labels are unique
except possibly final \(b,c\) phases, and these are distinguished
by continuation at \(i\) versus elsewhere. Thus given its
target vertex and continuation, the label of an incoming phase
is determined. Phase tags are distinct and have even ordinary
heights, all strictly below the anchor's height.

## Substitutability

The anchor \(D\) occurs exactly at the spine endpoint in every
accepted tree: tags are smaller and proper spine ancestors are
taller. A subtree containing \(D\) is a coded suffix. Inside a
tag or the anchor, all nodes except possible occurrences of
\(G\) and its leaf children belong to homogeneous perfect
\(F\)-skeletons (the base is fixed for each such skeleton).

**Ground cuts.** The outside context fixes the role of its
cut. Along a proper spine step, if one of the retained children
contains \(D\) the path has turned into a tag; otherwise the
children are the fixed chosen tag and the path continues. The
phase is identifiable by the tag in a continuing step. At a turn
the retained suffix and preceding prefix determine the parser
endpoints of the missing phase, so one-edge rigidity determines
its label; all children on the tag side are fixed by this label.
One cannot stop the spine in one completion and continue in
another, by prefix freeness at the parser's final vertex. Cuts
in the fixed \(D\) also have a unique filler. Thus any shared
nonspine ground cut has identical fillers. On the spine,
backward determinism gives the same start vertex for two
suffixes sharing a prefix. No direction variant restricts a
prefix, and no coded suffix can occur away from the spine.
Their distributions are equal. This proves sort zero.

**Pure rank-one factors.** An application is \(K[Z[t]]\).
Its first role is fixed by \(K\). With first cut on the spine,
a common plug contains \(D\) iff the second cut is on the
spine. A pure phase factor of length at least two cannot have
another role: in a perfect skeleton successive sibling heights
decrease by one, while all phase tag heights are even.
A turn into a tag retains a sibling containing \(D\); an
entry into the anchor has siblings of odd height one below
\(D\), not phase tags. A path entering a \(G\)-base has a
\(G\)-step, also not a spine phase. Thus factors of length at
least two that share a pure application have equal full
distributions by the parser's partial-map property. They
cannot share a pure application with identity or a one-step
factor by acyclicity and one-edge rigidity. Distinct one-step
factors sharing a pure application must have the same phase.
Only the inactive directions of \(c\) can vary. Both choices
are independently permitted on the spine. In any perfect
region, a one-step factor with a fixed homogeneous set of
siblings forces the identical plug in every direction. The
two \(c\)-directions are interchangeable there as well, so
their distributions agree. Identity has no distinct
pure comparison.

**Spine to off-spine.** A factor turning into a tag retains a
sibling containing \(D\) and all of its uses turn in this way.
In any use the fixed continuation fixes the target parser
vertex and its child position is the continuation direction.
The incoming-label property fixes the phase, hence the
fixed whole tag and the plug at any proper address within it.
This also covers cuts below a possible \(G\)-base. Factors
entering the anchor retain a sibling of its distinguished
height; this pins the entry into the fixed \(D\). Factors
beginning at \(D\) and proceeding inside it have the same
height witness. Hence such factors have singleton plug
sets. With a common plug, completions of two equal-type
factors share \(K\), and their ground distributions agree;
the full application distributions therefore agree.

**First cut off the spine.** Its completed subtree is fixed
by the ground-cut role proof. Two factors sharing a plug
there have paths inside the same homogeneous skeleton or
the same \(G\)-base. Any path using a \(G\)-step ends at \(a\)
and has plug set \(\{a\}\) everywhere. In a \(Q\)-skeleton
with internal \(G\)-bases a positive \(F\)-only path cannot
have plug \(a\): its endpoint is at or above the root of a
base. Thus it cannot share an application there with a
factor using \(G\). A distinct positive \(F\)-only pair
sharing an application has the same depth by height. At
depth one a distinct pair permutes the hole direction;
the active direction yields a permutation, all inactive
directions yield the same constant in a homogeneous tree.
An equal-type distinct pair therefore uses two inactive
directions. If the fixed siblings are a \(c\)-tag the
directions are both permitted on the spine. Otherwise
neither inactive direction can have a spine use. A turn
retains \(D\), which cannot be any sibling of the shared
off-spine perfect tree; a path beginning at the anchor
lies in a homogeneous perfect region. At depth at least
two an \(F\)-only perfect path has decreasing-by-one
sibling heights and cannot run on a proper spine, turn
there, or reach the anchor from it (its first anchor
sibling is taller than any tag). In all perfect-region
uses the last sibling equals the plug, including the
whole base tree. These are singleton plug sets; completions
are identical at the shared plug. Identity cannot share a
distinct comparison off the spine because a positive path
in the fixed completion strictly reduces subtree size.
This proves all equal-type cases in sort one.

## Evidence

Translate the constant-size phase macros into fixed templates,
allowing the finite direction choices through fixed auxiliary
nonterminals. Use the \(W_n\) composition grammar and its
reset-requiring variant, with binary association for every
composition. At each level a reset-only choice yields a tree
of \(O(n)\) size for ordinary witnesses, including auxiliary
symbols. Only words without \(c\) have value \(x\); their
single logical word has length \(3\cdot2^n-2\). All trees
over this word have that many distinct-height spine suffixes,
even when differing in tag orientations. The output-fibre
lemma admits the competitor and forces at least one such
tree in every evidence set/lock under its class quantifiers.
All other ambient terminals are irrelevant except in the
fixed base \(B\). \(\square\)
