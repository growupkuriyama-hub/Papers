# Fixed-signature lower bounds: a unary run code

**PROVED.** Suppose a finite onto observer has three distinct unary
terminals $U,B,C$ and positive integers $m_U,m_B,m_C$ such that their
respective powers induce $e,e,z$. Here $e,z$ are distinct idempotents
with $ez=ze=z$. Suppose an available leaf $a$ has value $x\in e(A)$
and $z(x)\ne x$. Then, at parameter bound one and fixed rule arity
bound $b\ge2$, on the original signature there are the same exponential
characteristic-evidence and semantic-locking lower bounds as in the
extension theorem (also for ordinary subtree DAGs). The result also
holds if $x=h(U(a))$ instead of $x=h(a)$.

For onto two-state signatures having two unary permutation symbols and a unary constant symbol, the following sufficient conditions are immediate. If one
permutation negates, designate it $U$, use any unary reset and choose a
leaf or its one-step $U$-image opposite the reset. If both selected
permutations are identities, the result applies whenever a leaf is
opposite a unary reset. In an entirely unary-along-path signature (no
branching terminals), this always follows from onto-ness: if all leaves
have a common value and no permutation negates, a unary reset to the
opposite value must occur. For larger signatures with no such leaf and
no unary negation this last inference is not valid.

## Proof

Use the words $W_n$ and their reversible acyclic logical stack graph
from baseline Lemma 5.1. Work at $n\ge1$. A logical $u,b,c$ is
implemented by $U^{m_U},B^{m_B},C^{m_C}$, respectively. The optional
one-step anchor places a final physical $U$ before the leaf. Logs or
tools are not needed in this proof.

### Distinct paths necessarily contain a glyph change

If distinct words label paths from the same logical vertex $P$ to the
same logical vertex $Q$, remove their common prefix. Neither remaining
word is empty, by acyclicity, and their first edges must be the two
different opening $b,c$ moves out of some $X_i Z$. As in Lemma 5.1,
both must complete their top-level task before reconverging: until the
tail $Z$ is exposed, their distinct opening markers survive; if
exactly one run has exposed $Z$, its current stack has at most the
weight of $Z$, whereas the other has larger weight. Each of the
completed branches contains a $u$-edge, because every level word has
at least one level-zero task. Thus each divergent factor uses at least
two glyphs, even after the common flanks are restored.

### Decorated parser and terminal anchor

Subdivide each logical edge of colour $G\in\{U,B,C\}$ into $m_G$
edges, labelled $(G,0),\ldots,(G,m_G-1)$, with private internal
vertices. It is still deterministic in both directions. Two decorated
paths with common endpoints induce equal partial maps: strip the unique
initial and final fringes forced by private endpoints and apply the
logical result to the remaining complete macros. There is no second
path confined to part of the same edge (unique incident edges and
acyclicity). The equivalence is over *all* possible starting vertices:
on any occurrence the endpoint phase labels force the same private
fringes before and after complete macros, and complete macros begin at
logical vertices. An empty alternative is only an empty path.

For the optional final $U$, first append one full logical $u$-edge
from the old accepting vertex to a new sink. This preserves the logical
partial-map property. At the old vertices, incoming labels are either
$u$ alone or contained in $\{b,c\}$ (the stack observation in the
baseline subdivision lemma); at the original accepting vertex the
incoming labels are contained in $\{b,c\}$ for $n\ge1$. If two old
paths with shared endpoints may acquire an occurrence using the new
edge, then its label $u$ must be last. Both labels are last $u$ by
the incoming-label property; strip the old common final $u$-edge by
backward determinism and use equality of the remaining partial maps.
If both paths already end at the new final vertex, strip their common
appended edge and apply the original partial-map property. The
remaining factors then end immediately before that appended edge
exactly at the same starts. This also covers a single $u$-edge
paired with itself and the empty factors. No old path with terminal
label other than $u$ acquires an additional occurrence. The appended
edge has a unique predecessor and its source had no outgoing edges.

Now subdivide as above and retain only the first edge of the appended
macro. Paths between retained vertices cannot visit any deleted vertex:
the deleted vertices lie beyond the new accepting vertex on a terminal
suffix with no exit. Restricting starting and ending vertices to the
retained graph therefore preserves the partial-map property. In this
graph distinct paths with common endpoints still contain a glyph
change in each: strip forced private flanks and the appended fringes
if present, then locate an old logical divergence as above.

### Erasing phases preserves the two sorts

In every encoded word a physical glyph change occurs *between* two
logical macros, even when the change is into the optional anchor
edge. A factor containing a glyph change therefore determines all its
decorated phases in every occurrence: the edge just before the change
has phase $m_G-1$, the edge after it has phase zero, and within any
same-glyph run the phases advance cyclically modulo (m_G). Apply this
from the change in both directions. Without a glyph change, a factor
need not determine its phases; this is why the previous divergence
property is required.

The complete encoded word determines all its phases. The same is true
of its suffix, independent of its prefix: first remove the known last
physical anchor edge if present (unless the suffix is empty), then
count backwards within each same-glyph run from a macro boundary.
The final anchor edge, when present, is always $(U,0)$. It follows
that if two ground suffixes share an accepting prefix, their unique
decorated suffixes share that prefix as decorated paths: the prefix is
decoded forward from the initial logical state, with the optional last
anchor edge also in phase zero. Backward determinism and the common
accepting state give both suffixes the same starting vertex. Every
accepting prefix for either suffix ends at that vertex, hence accepts
both. This proves untyped substitutability in sort zero, including the
leaf (empty unary suffix).

For sort one, if two different unary factors share an accepting prefix
and a ground suffix, their decorations give paths with the same ends:
the prefix is decoded from the left and the suffix from the right.
Their paths must differ and therefore both factors have a glyph change.
Each factor has the same decoration in *every* occurrence, by the
preceding phase argument. Their equal decorated partial maps imply
acceptance in precisely the same prefix/suffix environments even after
erasure. Identical factors need no comparison. This proves untyped
substitutability in sort one, including the empty context. Adding
unused terminals does not change the conclusion, since accepting
decompositions cannot delete any terminal occurrence.

### Evidence, presentations, and bounds

Macro composition acts by (e) off the resets and by (z) if at
least one reset is present. At anchor value $x$, only the unique
$c$-free logical word has output $x$; all other words have output
(z$x$). The code is injective: the right-to-left decoding recovers
phases, hence the complete macros, after discarding the optional final
edge. Thus the fibre is a singleton. The larger language is untyped
substitutable in both required sorts, and its output-fibre deletion is
typed substitutable by Lemma 3.7. Neither language is empty. The
baseline $W_n$ grammar and its two-copy reset-requiring version
apply literally with the three fixed physical runs; break any
concatenations of more than two operands into binary steps. They have
$O(n)$ rules and bounded costs, and the all-reset choices give ordinary
thickness $O(n)$. The mandatory singleton contains one unary node
per logical letter at a minimum, with each spine suffix of different
height. Its tree and ordinary subtree DAG sizes are
$\Omega(2^n)$. Lemma 3.7 forces it into both evidence notions under
the respective class-wide operator or learner quantifier. $\square$

## Scope

This proves the whole noncyclic non-LG lower side on two-state purely
unary-and-nullary signatures. It does not classify the cyclic case,
give a theorem for all noncyclic branching signatures, or use the
unpublished isolated-letter theorem.

## Constant-branch reset

**PROVED.** Suppose the observer has two distinct unary permutation
symbols $U,B$ and a constant terminal operation $F$ of rank $r\ge2$,
with constant value $y$. Suppose some leaf $a$ or some member of its
$U$-orbit has value different from $y$. The exponential lower bound
also holds here at parameter bound one, on the original signature.

Let the run lengths $m_U,m_B$ be the orders of the two permutations.
The physical alphabet uses $U,B,C$, with $C$ implemented as the
single frame $F(\Box,a,\ldots,a)$, with the hole always at the first
child. Use the same logical words $W_n$, with anchor $U^M(a)$, where
$M>2m_U$ and $x=h(U^M(a))\ne y$. Such $M$ exists by finite periodicity.
There are at most two consecutive logical $u$'s anywhere in $W_n$:
at level zero there is just one, two can become adjacent when two
level-zero children are consecutive, and higher-level words start and
end in a delimiter. For $n\ge1$ the body ends in $b$ or $c$. Hence the
physical $U^M$ run occurs exactly once, immediately before the final
leaf, and every path following the first child of all $F$-nodes is
recognized syntactically. A path taking any other child of an
$F$-node ends at a side leaf $a$.

**Fixed terminal run parser.** Append $\lceil M/m_U\rceil$ consecutive
logical $u$ edges to the unique sink, subdivide the whole graph as
above, and, if needed, truncate the last appended macro to reach
exactly $M$ additional physical letters. The one-edge extension
argument above works by induction. In that argument the stripped
prefixes of paths *ending at the new sink* may end with $u$ in the
later induction stages; this causes no exception. Any occurrence in
which such a prefix traverses the newest edge cannot read the last
appended $u$, since it is already at the new sink. To compare
successful occurrences of both complete factors, their stripped
prefixes must therefore lie in the old graph, where they already
have equal partial maps. For pairs with shared endpoints in the old
graph, an extra occurrence using the newest edge still requires
both factors to end in $u$ (the incoming-label property persists
after each extension); strip their common predecessor edge as above.
Distinct common-endpoint paths still have a divergence in the
original stack graph, so both contain a glyph change. After
subdivision and truncation only the final run can be incomplete.
The rightward suffix decoding is unchanged: the known final phase
is $(M-1)\bmod m_U$ when the suffix is nonempty and ends in $U$;
other run boundaries are macro boundaries. Thus the erasure
argument proves substitutability for words with the fixed long
terminal run.

**Ground operands.** In a ground application with a fixed outer
context, the path to its hole determines from the retained symbols
whether the hole is a side leaf ($F$ followed by a non-first child)
or on the distinguished spine. A side leaf must be filled by $a$.
For spine holes, ground distributions are exactly the physical
prefix distributions from the parser. When the plug is $a$, there
may also be accepting side-leaf environments; however, another
ground operand can share such an environment only if it too is
$a$. Conversely, a ground spine operand different from $a$ cannot
share a spine environment with $a$: a parsed spine suffix with
no phases starts at the new sink, whereas any nonempty suffix
starts strictly earlier by acyclicity and backward determinism.
Thus all shared ground applications either compare identical
operands or distinct spine suffixes with equal distributions, and
neither of the latter has extra side-leaf uses.

**Context operands.** A rank-one application has form $K[Z[t]]$.
If its first mark is a side leaf, determined by $K$, both compared
operands are the identity. With a spine first mark, call $Z$ pure
if its path never takes a non-first child of $F$. Any application
of a non-pure operand has singleton plug set $\{a\}$. Two pure
operands reduce to the physical factor comparison above unless they
are the identity; in the latter case, a distinct pure operand
cannot share a spine application (acyclicity excludes a nonempty
factor with the endpoint of an empty one). Any additional
side-leaf application of a pure factor requires it to be the
identity, which has no distinct comparison of this kind.

If a pure operand shares an application with a non-pure one,
the common plug is $a$. If the pure operand contains no $F$ then
its map is a permutation, unlike the constant map of the non-pure
operand on any carrier of size at least two. If the pure operand
contains $F$, its spine use ending in $a$ includes the whole final
$U^M$ run. This is its terminal segment, so the unique occurrence
of that run forces plug $a$ in *every* use. Consequently all
remaining distinct equal-type comparisons have singleton plug sets.
Both operands completed at that common plug share $K$, so their
ground distributions agree by the preceding paragraph; their
rank-one distributions therefore agree as well, because the plug
cannot vary. This proves typed substitutability in rank one.

The output of any reset-containing word is not necessarily $y$
if undoubled permutations are used outside the reset. Here, every
whole $u,b$ macro is identity, so the output is precisely $y$,
and the reset-free target remains in the singleton fibre of $x$.
The grammar, thickness and subtree-DAG arguments from the unary
theorem apply with $C$ the fixed $F$-frame and $U^M(a)$ a fixed
ground terminal template. The transformed trees remain injective
encodings because they have a syntactically distinguished spine.
This completes the proof.

**Consequence for two states.** In the subcase where every operation
of rank at least two is constant, every onto non-LG observer with at
least two unary permutation symbols is now covered, whether the reset
comes from a unary symbol or from a branching symbol. If a swap is
among the permutations, choose it as $U$; any leaf orbit then contains
both states. If all unary permutations are identities and there is
no leaf opposite any constant positive-arity operation, all leaves and
all such operations must have the same value, contrary to onto-ness.
If there are two different leaf values either one can serve as the
opposite value. This is a complete lower-side argument for this slice,
not a proof of the upper side for observers with only one unary
permutation symbol.
