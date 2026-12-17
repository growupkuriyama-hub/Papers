## Affine binary branching and a unary reset

**CONJECTURE (proof draft pending independent audit).** Let a two-state observer have a binary terminal $F$
which is XOR or XNOR, and a unary terminal $R$ which is a constant
reset of value $y$. Suppose a leaf $a$ satisfies either $h(a)\ne y$
or $h(F(a,a))\ne y$. Then the same native exponential lower bound
holds at parameter bound one, including for ordinary subtree DAGs.
This covers, in particular, every onto observer with this binary
terminal, this unary reset and at least one leaf and **no**
other positive-arity terminals: if all leaves and every $F(a,a)$
have value $y$, they generate only $y$ under $F,R$, contrary
to being onto.

Put $Q_0=R(a)$ and $Q_{j+1}=F(Q_j,Q_j)$. For all $j\ge1$ the
value of $Q_j$ is the diagonal constant of $F$, regardless of
$h(Q_0)$. Thus fixing such a tree on either side gives the same
permutation $g$. Choose $D=a$ if $h(a)\ne y$ and otherwise
$D=F(a,a)$ (with value $x\ne y$ by hypothesis). The graph for
$W_n$ uses $u,b$ each subdivided into two private phases and
uses the single letter $c$ as before. Append two new and
distinct private terminal phases $m_1,m_2$ after the old sink.
Each of the six binary phases $u_1,u_2,b_1,b_2,m_1,m_2$ has a
fixed $Q_j$ as sibling tag; use pairwise spaced heights $j\ge1$
with gaps at least two. Choose the tag of $m_2$ to have the
largest height. At each of these phases allow either continuation
orientation independently. Logical $c$ is simply the unary
frame $R(\Box)$. The terminal marker macro $m_1m_2$ and the
$u,b$ macros act as identity ($g^2=1$), and $c$ acts as $R$.

The graph is deterministic and backward deterministic, and
different label paths between common endpoints have equal
partial maps. Subdivision was justified above and in the baseline.
Appending distinct labels that are private to the terminal chain
does not change the property: paths reaching a new endpoint share
its forced terminal fringes; paths between old endpoints cannot
use them. Any old factor has no occurrence containing one of the
new glyphs. Every one-edge path is rigid. At any target, the
incoming labels restricted to *binary phases* form a singleton
or are empty: before appending markers this follows from the
baseline incoming-label statement (the only possible competition
at a logical target comes from $b,c$, and $c$ is unary); marker
targets have unique incoming labels.

**Recognizable spine and ground cuts.** The last binary phase
is a subtree $F(D,Q_{\max})$ or its mirror. No such tree occurs
in any tag: no tag has a parent with sibling $Q_{\max}$, as it
is maximal. Every proper spine suffix contains this last binary
phase, whereas tags and $D$ do not. A fixed sibling on a
spine-directed $F$-edge is a phase tag. A fixed sibling on a
turn into a tag is a proper spine suffix or $D$, hence never
a phase tag. In particular if $D=a$ it has no $R$ or $F$ root,
and if $D=F(a,a)$ its leaves are not wrapped by $R$.
At a proper anchor cut the fixed sibling is $a$, possible
only when $D=F(a,a)$; neither a phase tag nor a retained
continuation at a turn can be $a$ in that anchor choice.
These syntactic distinctions align cuts in any shared outer
context. Unary nodes encountered while following the spine
are necessarily $c$ steps, not tag atoms $R(a)$.
As in the other constructions, common environments of two
spine suffixes give the same start vertex by backward
determinism; the empty phase suffix at $D$ is recognized by
the terminal state, and prefix freeness rules out a proper
spine suffix under the same prefix. At a tag turn the known
prefix and retained suffix fix the missing edge by one-edge
rigidity; the fixed phase tag then forces its filler. A
proper anchor filler is fixed as well. Thus any two ground
operands sharing an environment have equal distributions.

**Pure factors with spine plugs.** A pure factor is a word
of binary phase frames and unary $R$ frames along the spine.
A pure operand cannot turn into a tag in another use, as
its $F$ siblings are tags, not retained continuations; it
cannot enter a proper anchor cut, since it has no $a$
sibling. A pure operand of length at least two never occurs
off spine. Two binary phase tags cannot be consecutive
siblings in a tag, because their heights are spaced whereas
a path in a tag decreases sibling heights by one. A unary
$R$ step inside a tag can occur only as its atom's last
step, preceded (if anything) by an $F$-step with sibling
$Q_0$, not a phase tag. No two unary $R$ steps can be
consecutive there. The anchor cannot contain a tagged
binary phase or a unary $R$ at all. Consequently, if two
pure factors share a spine application and have length
at least two, the parser partial maps give their full
distributions; the absolute orientation choices are
independent of prefix/suffix. An empty or one-edge factor
has no distinct phase path between the same endpoints.
In this remaining case, the same unary phase or empty
path means identical operands, and a single binary-frame
mirror is globally equivalent: both orientations are
permitted on the spine, and in a tag it uses the same
plug as its mirror (perfect shape forces it).

**At a turn or inside the anchor.** A factor turning into
a tag has a fixed sibling that is either a proper spine
suffix or $D$, neither available as an $F$ sibling in
any tag. This identifies the turn in every use and fixes
its retained continuation. At a whole-tag cut, backwards
reading that continuation fixes the target, and its at
most one incoming binary label fixes the tag, even without
the outer prefix. At a proper tag cut, the first sibling
inside the tag prescribes the tag height because the tag at
a phase has height $j\ge1$; deeper movement, including a
possible final $R$ inside an atom, prescribes the plug.
Thus all such operands have a singleton plug set. A factor
going into a proper descendant of $D=F(a,a)$ contains an
$F$ frame with sibling $a$, which occurs only inside $D$
in this anchor choice; its only plug is $a$.

These conclusions also settle all mixed spine/off-spine
second marks with the same first spine mark. A common plug
that is a proper spine suffix cannot be off spine because
it contains the last marker. The only possible mixed plug
is $D=a$, found also at leaves of the tags. If the pure
operand is empty, its first mark is the terminal anchor in
that use, which by the ground alignment must be the same
leaf in the other use; that other operand is also empty.
Otherwise the pure operand ends with the $m_2$ frame of
maximal tag, whose only possible uses are at the terminal
phase of the spine. Its plug set is therefore the
singleton $\{a\}$ too. Whenever two operands compared here
have singleton plug sets, their completed ground suffixes at
that plug share the given outer context. Ground distribution
equality gives rank-one distribution equality including
all outer-prefix changes.

**First mark off spine.** The two completed subtrees at
the mark agree by the ground role analysis. Off-spine
nonleaves are subtrees of tags (a perfect tree over the
atom $R(a)$); the only additional proper anchor subtrees
are leaves. A common plug determines the depth within such
a fixed tree. At depth zero the operands agree; at depth
one they agree or are an $F$-mirror pair. A mirror with
a phase tag as sibling has already been shown globally
equivalent. A mirror with any other tag-subtree sibling
has no spine uses (unless a phase tag, or a retained
continuation at a turn, or an anchor-entry sibling, none
of which is possible here). Its perfect-region plug is
forced. At depth at least two an operand running in a tag
has consecutive $F$ sibling heights or a final $R$ reached
through sibling $Q_0$. The same argument that excludes
multi-step pure factors inside tags excludes these paths
along the spine. Such a path cannot turn into a tag after
starting on the spine, because a retained continuation is
not from the tag family; nor can it enter the anchor, which
requires a fixed sibling $a$ or an unavailable shape.
Therefore every application is inside a tag, where the last
sibling and any terminal atom $R$ fix the plug. Equal completed
subtrees at that plug and singleton plug sets give equality
of distributions. This proves untyped substitutability in
both sorts.

Finally only the reset-free word has observed value $x$,
and its independent orientation choices all have
exponentially many spine nodes. The fixed terminal marker
does not affect ordinary thickness. The two grammars are
the standard level grammar and its reset-requiring version,
with $O(n)$ rules, ordinary thickness $O(n)$, arity at most
two and bounded operation costs. Lemma 3.7 now gives the
desired characteristic-set and semantic-locking exclusion.
