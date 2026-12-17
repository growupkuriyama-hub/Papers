# Exactly-two-leaf AND/OR: scoped DAG upper bounds

**Status.** The all-grammar DAG upper bound is **CONJECTURE**.
The two statements below are **PROVED**. They separate the reset
pairs and the repeated homogeneous spine obstruction from the
still-unresolved heterogeneous neutral spine. The results are
self-contained in the current learning model and are independent
of the disputed lower-side coding on this signature. By conjugating
the Boolean states and interchanging the two leaves, every statement
has its OR dual.

Let the fixed signature be \(\{f,a,b\}\), where \(f\) is binary AND
and \(h(a)=1,h(b)=0\). Let \(L\) be canonically substitutable at
parameter bound one. At sort one use \(\sim_L\) for equality of
the full distributions of context factors, and write
\(K[Z[t]]\) for applying a rank-one factor \(Z\) in the legal
environment \((K,t)\). Write \(\mathrm{dag}(t)\) for the number
of distinct ordinary subtrees of a ground term; for a context,
count the hole as an additional leaf. The same-type congruence
under template composition is the baseline distribution
congruence. All asserted representatives retain their type.

## A: the bad fibre needs no distributional shortening

In any finite linear nondeleting monadic grammar on this signature,
every realizable ground rank-zero pair of observed value \(0\)
and every realizable rank-one pair of constant-zero map has an
actual yield of size at most \(N(C+b_{\mathrm{ar}}\theta)\),
where \(N\) is the number of productive nonterminals, \(C\) is the
maximum number of terminal occurrences in a rule,
\(b_{\mathrm{ar}}\) is the rule's operand arity bound, and
\(\theta\) is ordinary thickness.

Indeed, at both sorts the requested type is precisely the presence
of a literal occurrence of \(b\) in the output (the free parameter
is not a terminal). This follows directly from AND: a closed tree
is the conjunction of its leaves, and a one-hole term function
is conjunction of its fixed leaves and its parameter. Choose an
actual witnessing derivation and trace the occurrence of \(b\) to
its owning production. In the productive nonterminal dependency
graph this supplies a path from the chosen nonterminal to a
production containing literal \(b\). Choose a shortest such path
with all side children productive; it has at most \(N\) rule
occurrences, terminal rule included. Fill every off-path operand
by a shortest ordinary yield, ignoring type. Because no terminal
is deleted, the selected literal \(b\) remains at the requested
sort. There are at most \(b_{\mathrm{ar}}\) such side yields per
path step and rule cost at most \(C\), proving the bound. For a
reachable pair this yield has the right distribution: actual
same-type yields of the same reachable nonterminal have a common
accepting application, so canonical substitutability equates
their distributions.

This reduces any proposed superpolynomial \(\tau_{\mathrm{rep}}\)
at rank one to good ground values and identity context maps. It
does not assert an evidence upper bound for a class or target
consisting solely of bad output values, since reachable intermediate
nonterminals there can still have good types.

## B: typed substitutability compresses homogeneous comb runs as DAGs

Let \(s\) be a ground tree and put \(C=f(\Box,s)\) or
\(C=f(s,\Box)\). Suppose \(L\) has an accepted application
\[
K[C^n[s]]
\]
for some \(n\ge1\). Then for every \(0\le k\le n\), the context
\(C^k\) has a same-type, equal-distribution representative
with \(\mathrm{dag}(s)+O(\log(n+1))\) ordinary DAG nodes. Moreover
\(C^k[s]\) has a ground representative of the same size bound.
The assertion holds for any choice of orientations within the
original homogeneous run. The bound is in DAG nodes, not expanded
size. It applies both to good and bad \(s\).

To allow arbitrary orientations, use the innermost occurrence of
\(f(s,s)\). The two frames \(f(\Box,s),f(s,\Box)\) give the same
ground completion there at a common plug \(s\), and have the same
map; hence they are distributionally equal. Congruence lets us
normalize the given run and each subrun to any fixed orientation.
It is therefore enough to prove the statement for a fixed \(C\).

Set \(T_0=s\), \(T_j=f(T_{j-1},T_{j-1})\) and \(C_0=C\).
For each subsequent \(j\) define \(C_j\) as the frame with fixed
sibling \(T_j\) facing the opposite direction from \(C_{j-1}\).
All \(T_j\) have type \(h(s)\), so every \(C_j\) induces the
identical map \(x\mapsto x\land h(s)\), which is idempotent.

We claim that as long as
\[
2^j+2^{j-1}-1\ \le\ n\qquad (j\ge1),
\]
one has \(C^{2^j}\sim_L C_j\). Induct on \(j\).
For the inductive step the previous identities imply
\[
 C^{2^{j-1}-1}[s]\sim_L
 C_{j-2} C_{j-3}\cdots C_0[s]=T_{j-1}.
\]
For \(j=1\) both sides here are \(s\). For \(j>1\) the equality
uses \(C_i[T_i]=T_{i+1}\); the preceding equivalence uses congruence
and the binary expansion of \(2^{j-1}-1\). Use the last
\(2^j+2^{j-1}-1\) factors in the accepted original run, replacing
the first \(2^j\) of them in two blocks of \(2^{j-1}\) by
\(C_{j-1}\), and replacing the last block and plug as displayed.
Since distributional equivalence preserves membership in the
specific enclosing context, this gives an accepted occurrence of
\(C_{j-1}^2[T_{j-1}]\). In this occurrence the factor
\(C_{j-1}^2\) and the opposite-facing \(C_j\) complete to the
same tree at the same plug \(T_{j-1}\): the cut for the second
factor simply takes the other root child, leaving \(T_j\) fixed.
Their types are equal, so the shared application makes their
distributions equal. The induction follows using congruence.

Let \(J\) be the largest available index (include \(J=0\) by
definition). Then \(n<3\cdot 2^J\), since the threshold for
\(J+1\) is \(3\cdot 2^J-1\). Write each \(k\le n\) as at most
two copies of \(2^J\) and at most \(J\) smaller powers.
Replacing the powers by \(C_j\)'s gives the desired representative;
when \(k=0\) use the identity hole. Each \(T_j\) adds at most one
distinct subtree to the common DAG and the composed spine adds
at most \(J+2\) new subtrees. Applying it to \(s\) adds no more
than this bound. The identities are global distribution
equivalences; the one particular accepted run is needed only
to obtain actual support for the induction.

Thus a general proof based on the expanded length of a repeated
single-good-tag comb, by itself, cannot give a mandatory DAG-large
positive example: such a comb has a small-DAG replacement in the
same ground distribution class (and can be replaced in the very
same accepted outer application). If a rare-fibre construction
would force a term of that exact shape and the surrounding
application is small-DAG, it cannot rely on excluding this
replacement selectively by its output type.

## C: the naive orientation fix still does not make a hard target

Consider the raw ordinary-thin grammar with seed
\(X_0=f(\Box,a)\), recursion \(X_i=X_{i-1}X_{i-1}\) or
\(f(\Box,b)\), and final plug \(a\). Its unique good ground
yield is the left-directed \(a\)-comb with \(2^i\) frames;
ordinary witnesses use the reset and have constant size. This
does **not** belong to the canonically substitutable class for
\(i\ge1\): the two leaf-sibling mirror frames share a plug \(a\)
in the bottom cherry but the mirror replacement at the root
with the longer good plug would produce a different good tree,
which is not accepted. No additional bad examples repair a
missing good completion.

Even if all orientations of the good comb are added, when its
length is at least three, the preceding law \(C^2\sim_L C_1\)
forces a non-comb good tree. In an accepted uniformly oriented
comb replace the two frames immediately above the bottom cherry
by \(C_1\); their plug is \(f(a,a)\), and the replacement
subtree is \(f(f(a,a),f(a,a))\). It has two non-leaf children
and so does not occur in an orientation-only comb. Thus a
hypothetical typed-substitutable completion of this scheme
must enlarge the good fibre, not only handle orientation.

## Exact remaining obstruction

The compression proof needs an accepted homogeneous run whose
bottom plug equals its fixed sibling \(s\), not merely the same
Boolean value. In a heterogeneous long spine the sequence of
all-good fixed siblings can be arbitrarily nonuniform, and a
general productive reaching application may provide a plug
different from all those siblings. A shared accepting context
cannot be inferred from type equality alone. Consequently this
does not yield polynomial DAG representatives for all neutral
context pairs or all good ground pairs, and it gives no reversal
of the noncyclic lower direction of T2. In particular it supplies
no polynomial expanded-node upper bound for the full monadic
class.

## D: a minimum-good witness cannot contain a superpolynomial homogeneous leaf comb

**PROVED (scoped lower obstruction).** Let \(G\) be a finite linear
nondeleting monadic grammar for a canonically substitutable language
on exact two-leaf AND. Suppose some shortest good example of \(L\)
has the shape
\[
C_{\sigma_1}\cdots C_{\sigma_n}[D],\qquad
C_L=f(\Box,a),\quad C_R=f(a,\Box),
\]
where \(D\) is good and has a cherry \(f(a,a)\). Then the displayed
run length \(n\) is bounded by a polynomial in grammar presentation
size, maximum rule cost and ordinary thickness, with the rule-arity
bound fixed. Here “shortest” refers to expanded size within the good
output fibre. No property of the bad output fibre, including its
finiteness, is assumed. The statement does not bound the size or DAG
of the anchor \(D\) itself.

In particular a proper good fibre consisting only of all orientations
of a fixed exponential-length leaf-tag comb above a fixed perfect
anchor cannot be made into a hard target by choosing any bad fibre
that has an ordinary-thin rank-one presentation. It fails independently
of the separate objection to adding all bad trees.

### Grammar paths and the local homogeneous estimate

Use the same polynomial-size normalization as Stage 2's one-colour
argument (proofs/cyclic_upper.md): introduce auxiliary nonterminals
for subexpressions, separate composition/application, units,
individual terminal constructions and literals. In particular pure
open-spine composition is binary except for one-frame wrappers.
Let \(N,T,B\) be the normalized number of productive reachable
nonterminals, ordinary thickness bound (at least one), and fixed
operand bound. A production owns at most one terminal. All syntax
in a derivation of any good output is good or neutral: every
actual \(b\) would survive and force output zero.

Choose a minimum-node derivation of the specified shortest good
tree. No path repeats a label. Indeed replacing the earlier
occurrence by the later one preserves type and is grammatical.
If the expanded contribution shrinks, this contradicts minimality
of the good tree. For equal sizes, every removed rule has
zero terminal count and every removed side operand has zero
expanded cost. Such operands are necessarily rank-one identities;
all ground values have at least one terminal. Hence the size-neutral
replacement is an identity substitution, preserving exact syntax
and decreasing the derivation-node count. This is again impossible.

Trace the owner of the root node of \(D\). Any descendant footprint
of a chosen derivation node is a contiguous rooted subtree, with
at most its unique argument plug omitted. If the footprint touches
the outer comb and does not contain the root of \(D\), it must have
an on-spine hole at or before \(D\)'s root. Indeed the downward path
from any comb node to this root follows its unique continuation, so
excluding that descendant requires the omitted plug on this path.
The context footprint then consists purely of a run of frames
\(C_L,C_R\). A footprint touching the outer comb and containing
\(D\)'s root necessarily belongs to an ancestor of its owner.
Consequently the owner's path contributes at most \(N\) locally
owned comb nodes; the at most \(BN\) hanging operands that contribute
any other comb node each carry an aligned homogeneous rank-one
run. It suffices to bound each of those runs.

Let \(X\) be such an operand, with contribution length \(m_0\).
Any orientation of its individual frames is equivalent to the
canonical \(C=C_L\), because \(C_L,C_R\) have identical Boolean
types and share the application with plug \(a\) at the cherry in
\(D\). In what follows preserving this normalization of words is
only a distributional operation, not a claim that the normalized
word remains a yield of the original nonterminal.

Inside the derivation of \(X\), restrict to children contributing
frames along its actual hole spine. In the normalized grammar
an aligned composition has at most two such children; a terminal
wrapper adds at most one frame along the path; a branch into a side
leaf adds none to this path. Keep zero-length composition children
if present. The length of the run at a node is the sum of its
aligned children's lengths plus its own \(0\) or \(1\) frame.
All path lengths in this binary derivation are bounded by \(N\).
Heavy nodes have run length \(>T\), and their minimal elements are
seeds. Each seed has at most \(2T+1\) frames; a subtree with \(q\)
seeds has frame length at most \(q(N+2)(T+1)\), by charging locally
owned frames and hanging light children to the at most \(q\) paths
to seeds. Consecutive seeds are separated by \(O(N(T+1))\):
between them, a branch off the two boundary paths from their lowest
common ancestor cannot itself be heavy, since it would contain an
intermediate seed.

Every heavy label has a short ordinary yield of reset type (constant
zero). Otherwise its short ordinary yield would be neutral, and
replacing that node in the specified minimum-good derivation would
give a shorter good output: the original contribution is twice its
frame length in expanded terminal count and \(T\) bounds the ordinary
yield. Likewise two occurrences of the same aligned rank-one label
have equal frame widths, since replacing the longer neutral occurrence
by the shorter one would reduce the original good output. These facts
supply the two nontrivial hypotheses of the Stage 2 one-colour
argument without requiring that every neutral context of the entire
signature be a power of \(C\).

### Algebra of the local estimate

For clarity, the following is the one-colour argument in the adapted
notation; its final physical splice count is exactly the Stage 2
monadic splice count, recalled below. If \(m_0\le H=N(N+2)(T+1)+T\),
we are done. Otherwise follow maximum-length children up to the last
node above \(H\). Its length is at most \(2H+1\) and it contains more
than \(N\) seeds. Choose two seeds of the same label, of common width
\(m\), at separation \(d\ge m\), with \(d=O(N^2(T+1))\); put
\(g=d-m\). Let \(\omega\) denote their common short reset alternative.
Replacing one seed or both in the original derivation produces
actual accepted applications of three reset contexts. In a fixed
application of \(X\), canonically orient all the residual homogeneous
frames by the cherry equivalence. The three contexts retain their
common map constant zero. Cancelling common outer pure fringes
with the supported same-type cancellation gives
\[
\omega C^d\sim_L C^d\omega,\qquad
\omega C^g\omega\sim_L \omega C^d.
\]
Thus \(z_0=\omega C^g\) is supported, \(z_0C^d\sim_L C^dz_0\),
and \(z_0^2\sim_L C^dz_0\).

For a node \(X_i\) on the selected heavier path let \(m_i\) be its
frame width, and let \(L_i,R_i\) be its residual prefix/suffix lengths
around the earlier chosen seed. Then \(m_i=L_i+m+R_i\), and
\(R_i\ge g+m\) because the second seed remains in this subtree.
Its shortest ordinary substitute \(\omega_i\) and its one-seed
substitute give actual reset yields in a common application. After
orienting the residual pure frames, they satisfy
\(\omega_i\sim_L C^{L_i}\omega C^{R_i}\). Choose
\(0\le p_i,q_i<d\) so that \(L_i+p_i\equiv0\pmod d\) and
\(R_i+q_i-g\equiv0\pmod d\). Then
\[
z_i=C^{p_i}\omega_i C^{q_i}
   \ \sim_L\ C^{v_i-d}z_0,\qquad
v_i=m_i+p_i+q_i\equiv0\pmod d.
\]
The exponents are nonnegative. Each actual code has expanded size
at most \(T+4d\), where the factor \(4\) counts the two terminal
nodes of a physical \(C\) frame. The values satisfy
\[
m_i\le v_i<m_i+2d,\qquad v_i>d,\qquad
v_i\le2v_{i+1}+2d+1.
\]
The initial value is at least \(m_0\) and the final value is
polynomial. Give a pure \(d\)-multiple block its own length as
value. A product containing a reset code, with sum of values \(V\),
is equivalent to \(C^{V-d}z_0\), by the commutation/square identities.

Construct a short reaching application of \(X\) from a shortest
productive dependency path and ordinary short yields in off-path
positions. The sum of the sizes of its outside context and plug
is polynomial in \(N,T,B\). Insert \(X\)'s one-seed actual yield,
normalize pure orientation, move whole \(d\)-blocks across \(z_0\),
and absorb the two residual blocks of length \(<d\) into the
exterior application. This gives acceptance of
\(C^{V_*-d}z_0\) in a fixed application, where \(d\mid V_*\)
and \(m_0-2d<V_*\le m_0\). More explicitly, if \(x\) is the first
seed's start and \(s\) the suffix after the second, the one-seed
word is \(C^x z_0 C^{d+s-g}\). Remove the two residues from
\(x\) and \(d+s-g\); adding \(d\) to the remaining total gives
\(V_*\), because \(d-g=m\).

The positive periods among exponents \(p\ge0\) with
\(C^p z_0\sim_L z_0\) are either absent or multiples of a least
period \(\delta\). Addition is by congruence and subtraction
by supported same-type cancellation. Comparing two exponents
accepted in the fixed application likewise gives a period
difference (each reset factor has type zero), so acceptance of
annotated products there is exactly congruence of their values
to \(V_*\) modulo \(D'\), where \(D'=\operatorname{lcm}(d,\delta)\)
in the periodic case and \(D'=\infty\) means exact equality
otherwise. If \(\delta\) is finite, then \(C\sim_L C^{1+\delta}\):
a context accepting \(z_0\) also accepts \(C^\delta z_0\) and
\(C^{2\delta}z_0\), giving a shared application with outside
prefix \(C^{\delta-1}\) and plug \(z_0\) applied to the accepted
ground plug. Both compared powers are neutral. Hence if \(m_0\)
exceeds \(\delta\), shrink it by a period in the very original
good example; this contradicts the supposed shortest size.

### Quantitative termination of the local estimate

Let \(\lambda=\min(V_*,D')\). Choose a superincreasing list of
path values with total less than \(\lambda\): start from the
polynomial bottom value if it fits, and each time take the
next available value upward just above the current sum,
stopping if the new sum reaches \(\lambda\). Since
\(v_i\le2v_{i+1}+2d+1\) and \(v_0\ge\lambda\), if there are
\(M\) choices then \(\lambda\le3^M(v_{\mathrm{bottom}}+3d+2)\),
where the bottom term is the last path value.
Fill \(V_*\) minus the selected total greedily in descending
path order with the codes \(z_i\). The first quotient is zero
as \(V_*\le m_0\le v_0\). Later quotients are bounded by a
constant, using that recurrence and \(v_i>d\); the remainder
at the bottom is a short pure block and divisible by \(d\).
The resulting prefix, arbitrary permutation of the selected
codes, fixed filler and fixed plug produce accepted examples
of polynomial expanded length in \(M,N,T\).

Apply the **monadic splice count** of Stage 2's one-colour proof.
Its hypotheses are exactly the ones just verified: polynomial
expanded length of displayed trees, all named code permutations
accepted, unique ownership of marked code start nodes, and a
fixed application giving an exact acceptance residue with distinct
subset sums below that modulus. For completeness, the count
uses a derivation operand containing between \(M/(3B)\) and
\(M/2\) marks. The operand has a contiguous spine footprint
and at most one excluded plug subtree. Record its label, cut
role, endpoints with code index and local offsets when needed,
and piece/address of any off-spine plug. There are polynomially
many records in expanded tree size and \(M,N\). Splicing two
operands with the same record retains the fixed code fringes
and any same off-spine plug but exchanges the complete code
subset spanned. Its acceptance in the fixed application forces
equality of the subset sums, hence equality of the indexed subsets
by superincreasing values and the below-modulus bound. For each
record the identical subset of \(j\in[M/(4B),M/2]\) code indices
must form a contiguous block, allowing at most
\(j!(M-j+1)!\) permutations. The ratio to \(M!\) gives an
exponential-in-\(M\) counting loss. Therefore
\(M=O_B(\log(N+T+2))\), and \(\lambda\) is polynomial.
This count applies directly to the binary physical frame \(C\);
it never assumes that a selected code has no side subtree.

If \(\lambda=V_*\), then \(m_0<V_*+2d\) is polynomial.
Otherwise \(\delta\le D'=\lambda\), and the period argument
above forces \(m_0\le\delta\). This proves the bound for
each hanging aligned context and therefore for \(n\).
It is a structural obstruction for a particular shortest-good
shape, not a polynomial DAG upper bound for arbitrary AND
observers: the remaining challenge is long heterogeneous
good frames whose fixed siblings induce identity but are not
interchangeable merely because their values agree.

## E: a universal bad application cannot be used to fill missing cases

**REFUTED (saturation by the whole bad fibre).** If the bad fibre
of a canonically substitutable rank-one language on AND contains
every tree with a \(b\)-leaf and the good fibre is nonempty, the
good fibre contains every all-\(a\) tree. In fact, take any two
neutral contexts \(Z,Z'\). The application with identity outer
context and plug \(b\) accepts both, so \(Z\sim_L Z'\). Every
good term is \(Z'[a]\) for a neutral \(Z'\), obtained by cutting
one leaf. Cutting a leaf from an accepted good term shows that
the application with identity outer context and plug \(a\)
accepts one neutral factor and therefore all. Thus a proper
nonempty good fibre cannot be completed by adding all bad trees,
even though the two output types are disjoint. More generally a
single common bad application equates every neutral context in
its incident set; wherever one of those contexts accepts a good
completion, every member of that set must do so too.

## F: heterogeneous witnesses must alternate genuinely, not just at a few boundaries

**PROVED extension of D.** In a shortest expanded good example,
fix a root-to-leaf path and a consecutive interval of frames
with a common good sibling \(s\). If their orientations are all
the same, or if some occurrence of \(f(s,s)\) in an accepted
tree makes their two mirror frames equivalent, the interval
length is polynomial in \(N,T,B,|s|\). In particular, a shortest
good output whose entire spine is the concatenation of only
polynomially many such intervals, with polynomial-size fixed
siblings, cannot have a superpolynomial spine length.

To see this, in the shortest good derivation mark the owners
of the first physical node in the interval and of the first
physical node immediately after it. There is a node after any
interval of frames, even when it is the terminal leaf. Delete
the two paths to the owners. At most \(2N\) nodes are deleted,
and at most \(2BN\) hanging derivation components remain. A
component touching the interval but containing neither marked
physical node must have its footprint wholly aligned within
the interval on the path: a wrong start before the interval
would contain its first node, and a footprint reaching past
the interval would contain its first omitted boundary node.
If its hole were off path it could not stop before that latter
node. Thus any such component carrying interval marks is a
rank-one product of the repeated physical frame with sibling \(s\).
The adapted local estimate of D uses only a single neutral frame,
its uniform additive cost, and availability of short reset
alternatives at heavy derivation nodes; it applies to this frame.
Replace the constant cost two of \(C\) by \(1+|s|\) in its
explicit blocks. Every numerical padding/counting bound remains
polynomial in \(N,T,B,|s|\). The omitted paths contributed
only \(2N\) physical frames, proving the claim. This gives no
general bound on the number of distinct adjacent frame blocks.
