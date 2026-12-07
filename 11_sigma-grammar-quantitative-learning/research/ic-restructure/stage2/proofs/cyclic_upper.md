# Cyclic upper-side reduction (Stage 2, Step 3)

## Scope and the right parameter

The goal is a polynomial bound on representative thickness
\(\tau_{\mathrm{rep}}\) for productive reachable typed nonterminals,
not on the length of their shortest same-type grammatical yield.
The exponential typed-thickness example in the live manuscript
applies to every non-LG observer, even in the cyclic case. It is
not a counterexample to T2: the example alone neither places its
language in the canonically substitutable class nor bounds the size
of a representative outside the given nonterminal language.

## U1: unary signature, one identity letter and one reset colour

**PROVED reduction, conditional on the unpublished 02-v3
isolated-letter theorem (Thm. B, `thm:isolated-letter`).**
For this slice, that theorem implies the polynomial
\(\tau_{\mathrm{rep}}\) bound of Paper 11 and hence existence of
a polynomial-total-size characteristic sample for the baseline
reconstruction and a polynomial-total-size semantic locking
sequence for its text learner. No claim of a self-contained
proof of the cited theorem is made.

Let \(\Pi\) be the positive-arity terminal alphabet (all unary),
\(a\in\Pi\) the sole permutation letter, inducing identity, and
each other letter induce the same constant \(y\). Assume there is
at least one such reset (the LG case was already settled). Write
\(w[d]\) for the unary chain labelled by \(w\in\Pi^*\) ending
in literal leaf \(d\). Every one-hole context is a word in
\(\Pi^*\), and factors use the concatenation order from root
toward leaf. The type of a nonempty word is \(1\) for \(a^+\)
or \(\zeta\) otherwise. In the monoid \(U_1=\{1,\zeta\}\),
\(\zeta\) is a zero, and \(a\) is isolated in the exact sense of
02-v3. Empty contexts have size zero.

Fix a productive reachable monadic presentation \(G\) of a
canonically substitutable language \(L\). A sort-1 output template
is a unary chain of terminal nodes and sort-1 operand symbols,
ending with the parameter. A sort-0 template has the same kind of
prefix and ends with either a literal leaf or its sole sort-0
operand. These statements follow because a unary chain has exactly
one node of arity zero and every parameter or operand must occur.
A derivation from a sort-0 nonterminal therefore has a unique
ground-operand chain, with only context operands off that chain.

For any literal leaf \(d\) define
\[
 M_d=\{w\in\Pi^+:w[d]\in L\}.
\]
For two positive factors \(v,v'\) of the same \(U_1\)-type
sharing a two-sided context \((p,q)\) of \(M_d\), their unary
contexts share the actual application \(Z\mapsto p[Z[q[d]]]\)
in \(L\). They have equal full sort-1 distributions in \(L\) by
canonical substitutability. Restricting that equality to
applications ending in the literal \(d\) proves that \(M_d\) is
\(U_1\)-substitutable. Omitting the empty word makes no difference
to the distribution of a nonempty factor. In particular it neither
forgets nor identifies distinct literal leaves within a shared
application. Applying a leaf-erasing map simultaneously to all
leaves would not justify the same conclusion.

### A CFG for a fixed-leaf slice with polynomial thickness

Keep the original context nonterminals and all of their rules,
reading each template prefix as a string of unary letters and
context nonterminals in their physical order. For each sort-0
nonterminal \(X\) keep a copy \(X^{(d)}\), using each ground-end
rule only if the literal at its end is \(d\), which is then erased;
replace a ground operand by its \(d\)-copy. Use the corresponding
copied starts (a fresh start with unit productions suffices).
Induction on derivations gives exactly the word-prefix language
of the literal-\(d\) slice, temporarily including the empty word
when \(d\in L\). A productive context nonterminal keeps its
ordinary least yield unchanged. Each productive ground copy
has a simple path of at most \(|N_0|\) ground rules to a literal
\(d\), with all intervening context operands productive: replay
any successful derivation's ground chain and remove a repeated
ground nonterminal by using the lower derivation at the upper
occurrence. Fill all context operands along the resulting chain
by their original least yields. With original ordinary thickness
\(\theta\), cost bound \(C\) and rule-arity bound \(b\), this gives
a word of length at most \(|N_0|(C+b\theta)\).
The total CFG size is polynomial in the original encoded
presentation size, since each prefix lists exactly the symbols
of its original template and adds at most one start edge per start.

Trim inaccessible or nonproductive symbols. To obtain a binary
grammar with unit and empty productions, separate unary terminals
as new symbols of size 1 and introduce auxiliary nonterminals
for the consecutive tails of each listed right-hand side. An
auxiliary tail has a shortest word no longer than the sum of the
ordinary shortest lengths of the entries of that right-hand side,
so the grammar remains polynomial in size and thickness. For
each symbol that has some positive word retain exactly its
positive derivations by the usual empty-removal construction:
on a binary rule keep the positive-positive option and the unit
options for nullable children; keep productive positive units
and positive terminals. This creates at most three rules per
binary rule. The least positive word lengths are polynomial:
in any positive derivation trace a path to a chosen terminal
leaf, maintaining productivity of all siblings; delete a
repeated label on this path, retaining that terminal leaf, and
fill every off-path child by an ordinary least yield. This gives
a length at most \(1+mT\) if the old binary grammar had
\(m\) nonterminals and ordinary thickness \(T\). Trim again
after removal. For each remaining production \(R\), reach its
left-hand side from the fresh start by a simple path of length
at most \(m\), fill each off-path sibling with an ordinary least
positive word and fill the operands of \(R\) similarly. The
resulting successful word uses \(R\) and has length at most a
fixed polynomial in \(m,T\). Thus the *production-occurrence
thickness* \(\bar\theta\) of the 02-v3 normal form, not only
the largest least nonterminal length, is polynomial. The resulting
grammar \(H_d\) is reduced, empty-free and has precisely rules
\(X\to YZ,X\to Y,X\to \sigma\). Each retained symbol preserves
its nonempty yields. If a context nonterminal occurs in some
positive derivation in the slice, and a positive yield is used
there, it remains accessible after these transformations.

### Context representatives

For the identity type of a reachable sort-1 nonterminal,
the empty word is a valid representative if it is a yield.
Otherwise choose a positive pure yield \(v\). Reachability of
the typed nonterminal supplies a successful application of \(v\)
in \(L\); fix the literal \(d\) at the end of its output tree.
The normal-form grammar \(H_d\) uses the nonterminal in a positive
accepted derivation. By the isolated-letter theorem, a word
\(a^k\) of polynomial length has the same distribution as \(v\)
in \(M_d\). It shares the original successful application
ending in \(d\) with \(v\), and both have the same map on states.
Canonical substitutability in \(L\) now gives equality of their
**full** distributions, not just their distributions in that
one slice.

For the (sole) reset type, a shortest witness in the grammar
is already polynomial. Follow any derivation of the relevant
context nonterminal to an occurrence of a reset terminal,
using a simple productive path of context nonterminal labels
to a rule containing that terminal; fill all other operands
by ordinary least yields. The resulting word has at least one
reset, hence correct type, and length bounded by
\(|N_1|(C+b\theta)\), up to an inessential additive root term.
All same-type yields of a reachable typed nonterminal have the
same distribution, so this is a representative.

### Ground representatives

Fix a reachable ground typed pair \((X,p)\). Start with a
derivation of its type and consider the unique ground-operand
chain. If \((Y,q)\) repeats on that chain, replace the upper
derivation by the lower one: the resulting value at \(X\) has
type \(p\), since every enclosing template's type is a
function of its argument types, and it is still a grammatical
yield of \(X\). After deletion there are at most \(2|N_0|\)
ground rules on the chain. At every rule the sort-1 operands
are reachable typed pairs (put the whole derivation in an
accepting context for \((X,p)\)). Substitute their short
representatives proved above. Equality of distributions is a
congruence under each template by Paper 11's distribution
congruence lemma, and typing is a homomorphism. Thus the
result has full distribution \(\mathrm{Dist}_L(X,p)\), still
has type \(p\), and has polynomial size because each rule has
cost at most \(C\) and at most \(b\) operands. It need not
be generated by the *given* grammar, only by the full template
signature; all unary contexts and ground trees are generated
by nullary templates there. This completes the U1 reduction.

## U3 with one reset colour and identity: full quantitative lift

**PROVED (proof below).** The U1 upper bound extends to arbitrary
fixed finite ranks if the sole unary permutation is identity \(a\)
and all other positive-arity terminals are constants of one
common value \(y\). Leaf types need not be all the same. This proof
adapts the seed, periodicity, and permutation-counting method
of unpublished 02-v3, but proves the needed statements below,
including the different splice for side branches. It does not
invoke the unpublished theorem as a black box.

Write \(\sim\) for full sort-1 distribution equality in \(L\).
A rank-one object is uniquely a word of elementary frames:
the root-to-hole path, recording at each step the terminal,
hole-child position, and literal ground siblings. Concatenation
is composition in root-to-hole order. The alphabet of frames can
be infinite, but each relevant word is finite. Write \(a^j\)
for the pure words. Actual terminal-node size is additive;
on pure words it equals the exponent. Because every terminal
other than the unary \(a\) is constant on its inputs, every
non-pure one-hole object has the same reset map. Conversely an
identity object is exactly a pure word, including the empty
word (a spine with only unary \(a\)'s cannot carry side branches).

The relation \(\sim\) is a congruence for composition by the paper's
distribution-congruence lemma. We will also use same-type
cancellation: if \(g u\sim g v\) and has nonempty distribution,
and \(u,v\) have the same map, then \(u\sim v\). Indeed, an actual
shared application \(K[g u[t]],K[g v[t]]\in L\) gives the application
with outer context \(K g\) on \(u,v\); canonical substitutability
applies. For right cancellation absorb \(g\) into the ground plug
instead. In particular cancellation holds when both compared
inner objects contain a reset. For any reachable grammar
nonterminal, its same-type actual yields share an application
from a successful occurrence, so have equal distributions.

### Normalization and the seed construction

Normalize the grammar by naming the subexpressions of
each template, with rank one for a subexpression containing
the template's formal parameter, and rank zero otherwise.
An operand marker of rank one is combined with its subtree
by composition/application, and a rank-zero marker is a unit.
A terminal-rooted operation combines the auxiliary symbols
of its children. Separate \(a\) as an elementary constant
rank-one object if needed, so pure context derivations use
only binary concatenation, units, and leaves \(a\) or the
identity. These transformations preserve the original
nonterminal languages. They have polynomial size, maximum
rule cost 1, fixed maximum operand arity \(B\ge2\), and
polynomial ordinary thickness: the least original yields
of the at most \(b\) operand occurrences in each subtemplate
give it size at most \(C+b\theta\), under the original cost
and thickness bounds. Trim to productive and reachable
symbols. From now on let \(N\) count normalized nonterminals
and write \(T\ge1\) for a bound on their least yields.

Fix a reachable rank-one nonterminal \(X\) with an identity
yield. If it has the empty yield, there is nothing to prove.
Otherwise take a least pure yield \(a^n\), minimizing
the derivation node count among derivations of that size.
Every node in this derivation yields a pure context, since
the templates are linear and non-deleting and the result
has no non-\(a\) terminal. Its derivation is thus binary,
with possibly unary and identity nodes. Here is the needed
elementary structure.

* No path repeats a nonterminal label: replace the higher
  subderivation by the lower, which does not increase pure
  length and removes nodes. Thus ordinary path length is
  at most \(N\); likewise equal labels in different positions
  have the same pure length by switching in the shorter one.
* A node of pure length greater than \(T\) (a *heavy* node)
  has a least ordinary yield of size at most \(T\) which is
  not pure, else the chosen root length decreases. Call a
  heavy node without heavy children a *seed*. Each seed has
  length at most \(2T\). They are disjoint. A subtree with
  \(j\ge1\) seeds has length at most \(j(N+2)T\): its heavy
  nodes lie on the at most \(j\) paths to seeds, and each
  non-seed heavy node has at most one light child. The gap
  between the left endpoints of any two consecutive seeds
  is at most \(2NT\): between them lie the two boundary
  paths from their LCA, each with at most \(N\) off-path
  light subtrees, together with the first seed (a slightly
  weaker \(2(N+1)T\) bound also suffices). No hanging subtree
  strictly between consecutive seeds can itself be heavy.
* Follow the heavier child from the root, and let \(i^*\)
  be the last index containing at least \(N+1\) seeds.
  If there are not that many seeds, the preceding bound
  is already polynomial. Otherwise the node \(X_{i^*}\)
  has at most \(2N\) seeds (both children have at most \(N\)),
  hence length at most \(2N(N+2)T\). Its seeds are consecutive
  in the full derivation. Among its first \(N+1\) seeds there
  are two with a common label \(Y\); their left endpoints
  are \(x\) and \(x+d\), with \(d=O(N^2T)\). Let their common
  pure size be \(m_Y\), \(g=d-m_Y\ge0\), and let \(s\) be
  the pure suffix length after the second. Fix a short reset
  yield \(\omega\) of \(Y\).

Replacing both seeds, the first, or the second gives three yields
\[
 a^x\omega a^g\omega a^s,\quad
 a^x\omega a^{d+s},\quad
 a^{x+d}\omega a^s .
\]
They have the same reset map and share a reaching application for
\(X\), so they are equivalent. Cancel the common pure fringes
(each resulting inner object is still reset) to obtain
\(\omega a^d\sim a^d\omega\) and
\(\omega a^g\omega\sim\omega a^d\).
With \(z_0=\omega a^g\), this implies
\[
 z_0a^d\sim a^d z_0,\qquad z_0^2\sim a^d z_0,
 \qquad \operatorname{Dist}_L(z_0)\ne\varnothing .
\]
The last fact follows because \(z_0\) occurs in the first
displayed yield. If \(z\sim a^e z_0\) for some nonnegative
multiple \(e\) of \(d\), attach the annotation value \(e+d\)
to \(z\). Give each pure block \(a^R\), \(d\mid R\), value \(R\).
The value of a specified product is the sum of its values,
and provided that product contains a reset code, it is
equivalent to \(a^{V-d}z_0\) where \(V\) is that sum. This
follows by commuting pure \(d\)-blocks past the base and
using the square identity. No assertion that an annotation
is unique is needed here.

Let \(X_i\) denote each node on the chosen path through \(i^*\),
including \(X_0=X\), and let its pure length be \(n_i\).
Inside \(X_i\), replacing the first seed gives
\(a^{L_i}\omega a^{R_i}\), where
\(n_i=L_i+m_Y+R_i\) and \(R_i\ge g+m_Y\).
The ordinary short reset yield \(\omega_i\) of \(X_i\) has
the same map as this word, so they have equal distributions.
Choose \(0\le s'_i,s_i<d\) so \(L_i+s'_i\) is divisible by
\(d\) and \(R_i+s_i\equiv g\pmod d\). The code
\(z_i=a^{s'_i}\omega_i a^{s_i}\) has actual size at most \(T+2d\),
and is equivalent to \(a^{L_i+s'_i+R_i+s_i-g}z_0\), with
annotation value \(v_i=n_i+s'_i+s_i\). The exponent is
nonnegative since \(R_i\ge g+m_Y\). Thus
\[
 n_i\le v_i<n_i+2d,\qquad v_i\le2v_{i+1}+2d,\qquad v_i>d
 \quad (i\le i^*,\text{ where applicable}).
\]
Every \(v_i\) is divisible by \(d\); \(v_{i^*}=O(N^2T)\)
and \(v_0\ge n\).

### Periods, selection, and a short fixed filler

The set of \(p\ge0\) with \(a^p z_0\sim z_0\) is closed
under sums by congruence, and under nonnegative differences
by same-type cancellation (all \(a^p z_0\) are reset and
the base has nonempty distribution). Therefore it is
\(\{0\}\) or the multiples of a least positive \(p_0\).
For any fixed application accepting one \(a^p z_0\), the set
of accepted nonnegative exponents is thus one value or one
full residue class modulo \(p_0\): any two accepted exponents
give equivalent reset objects and their difference is a
period, while a period may be added or subtracted by
congruence. If \(p_0\) is finite, then \(a\sim a^{1+p_0}\):
take an application accepting \(z_0\), add \(a^{p_0-1}\) above
the input hole and plug \(z_0\) below it; it accepts both
\(a,a^{1+p_0}\), of the same identity type. Thus any positive
pure length is equivalent to one in \([1,p_0]\).

Take a short reaching application \(K[Z[t]]\) for \(X\)
by following a simple productive nonterminal path from
the start and filling siblings by ordinary least yields.
The expanded size \(|K|+|t|\) is \(O(N(1+BT))\); replacing
\(Z\) by the identity counts exactly these nodes. The
second of the three seed yields above is accepted there.
Write it as \(a^x z_0 a^{d+s-g}\) and move the largest multiple
of \(d\) in the right exponent to the left of \(z_0\).
Move the residual left exponent modulo \(d\) into \(K\),
and the residual right exponent into \(t\); denote the
new pair by \(K_*,t_*\). We have an accepted object
\(K_*[a^{V_*-d}z_0[t_*]]\) with \(n-2d<V_*\le n\)
and \(d\mid V_*\). Indeed the two removed residues sum
to less than \(2d\), and \(d-g=m_Y\). Put
\(D=\mathrm{lcm}(d,p_0)\) if a positive period exists and
\(D=\infty\) otherwise. For any specified product with a reset
code, its completion in this application is accepted
exactly when its value is congruent to \(V_*\) modulo \(D\),
where modulo infinity means equality.

Put \(\Lambda=\min(D,V_*)\). Choose a superincreasing sequence
\(w_1,\dots,w_M\) from the annotated path values in reverse
index order, with sum less than \(\Lambda\), and
\(\Lambda\le3^M(v_{i^*}+d)\). Here are the selection details.
If \(v_{i^*}\ge\Lambda\), choose none. Otherwise start with
\(v_{i^*}\). Given current sum \(S\) and last chosen index
\(j\), take the largest index \(i<j\) for which \(v_i>S\);
it exists because \(v_0\ge n\ge\Lambda>S\).
The recurrence above gives \(v_i\le2S+2d\), since
\(v_{i+1}\le S\). If adding it reaches \(\Lambda\), stop;
otherwise append it. In either case the new or stopping
sum plus \(d\) is at most \(3(S+d)\). This proves the
bound and the chosen values have distinct subset sums.

When \(M>0\), fill the remaining value
\(V_*-\sum w_j\) by a fixed product \(Q\) of polynomial size.
The remainder is positive, less than \(n\), and divisible
by \(d\). In forward path order greedily append
\(\lfloor R/v_i\rfloor\) copies of \(z_i\) and replace the
current remainder \(R\) by its modulus. The first quotient
is zero and each later quotient at most three, since
\(R<v_{i-1}\le2v_i+2d<4v_i\). The final remainder is less
than \(v_{i^*}\); append its pure \(a\)-block. There are
\(O(N)\) copies of polynomial size. Together with
\(K_*,t_*\), this gives \(M!\) specified accepted trees
\[
 K_*[z_{\pi(1)}\cdots z_{\pi(M)} Q[t_*]]
\]
with expanded size \(m\) polynomial in \(M,N,T\) (the
indices on the \(z\)'s here denote the selected annotation
instances). No claim that a thin grammar enumerates only
these permutations is required.

### The monadic splice count

Fix one leaf in the common ground tree \(t_*\). In every
displayed tree designate the path obtained by following
the holes of all frames through \(K_*,z_{\pi(1)},\ldots,
z_{\pi(M)},Q\), then following that fixed leaf path in
\(t_*\). The path orders these pieces. Each piece is
a disjoint part of the expanded syntax: its frames plus
their side branches, or the ground \(t_*\) subtree. Mark
the first spine node of each selected code instance;
it exists because each code is reset and nonempty.

Choose any derivation of a displayed tree from the normalized
grammar. Its terminal occurrences have unique owners among
the derivation nodes, by linear and non-deleting substitution.
The weight of a derivation node is the number of marked
terminal nodes in its descendants, including itself. It is
the sum of its children's weights and at most one locally
owned mark. For sufficiently large \(M\), pick a node of
weight above \(M/2\) minimal in the ancestor order toward
the leaves (none of its children exceed \(M/2\)); a child
of that node has weight in \([M/(3B),M/2]\). This follows
from the bound \(B\) on child count and the at most one
local mark. Use that child for the splice.

The physical footprint of the chosen nonterminal in the
expanded tree is a rooted subtree, with at most one
descendant plug subtree omitted: a rank-zero operand has
no hole, and a rank-one operand's sole hole keeps the
plug provided by the rest of the derivation. Its root is on
the designated path since it contains a mark. The footprint
intersects that path in one interval, ending at the removed
plug if the hole is on the path, or extending to the fixed
leaf if it is not. For rank zero the interval also extends
to that leaf. Let \(I(\pi)\) contain all selected code
instances whose complete spine interval lies in this interval.
Its cardinality differs from the mark weight by at most one,
from the code starting in the interval but cut at its
end. Thus for all sufficiently large \(M\),
\[
             M/(4B)\le |I(\pi)|\le M/2 .
\]

Record the chosen nonterminal, the cut mode (ground,
rank-one with the hole on the path, or rank-one with the hole
off it), and the endpoints of its half-open spine interval in
integer depths. The lower endpoint is the root of the chosen
subobject, including depth zero when that root is the literal
root of the final tree. The upper endpoint is the plug-root
depth for an on-path hole, excluding the plug, or one past the
literal endpoint leaf for a rank-zero or off-path cut.
An endpoint strictly inside a selected code is recorded with
its code index and local spine offset; a code boundary is
marked separately. The fixed pieces \(K_*,Q,t_*\) occupy the
same depth ranges across all permutations: total lengths of
the permuted codes do not depend on their order. If the
chosen rank-one hole lies **off** the designated path,
also record its ground plug location as a fixed piece
identifier or a selected code index and an address local
to that piece. This latter certificate is well-defined
because the off-path hole lies inside a side subtree of a
unique frame, or inside \(t_*\), all of which belong to
well-defined pieces. For each fixed or variable piece the
number of such local addresses is at most its expanded
node count. The coarse record therefore has at most a
polynomial number of possibilities in \(m,M,N\).

For the same record in two permutations, replace the
chosen nonterminal's subderivation in the first by that
of the second. This is a legal grammar derivation. If the
hole is on the designated path it retains the suffix
of the first tree after the cut, and the common end
records rejoin any split code with the very same code
at the same local offset. At the start the same reasoning
rejoins a split code. If the hole is off the path, the
ground plug left by the first tree is syntactically
identical to that of the second by the extra piece/address
record, so the inserted suffix plus its side tree is
exactly the second derivation's suffix (and only the
start split needs rejoining). Rank zero is simpler.
In any of the fixed pieces \(K_*,Q,t_*\), the same depth
locates the same terminal and sibling frames in both paths
within that piece, because the permuted code block has invariant
total spine length. Thus a splice starting inside \(K_*\) or
ending inside \(Q\) or \(t_*\) rejoins two fragments of one and
the same fixed piece. A cut at a section boundary simply keeps
the pieces on their specified sides. This gives an accepted
tree in the same fixed application whose selected code multiplicities have changed by
\(-\mathbf 1_{I(\pi)}+\mathbf 1_{I(\pi')}\). In particular
the fixed pieces remain fixed and not even an off-path
cut changes an untracked side branch. The fixed application
value condition now gives equality of the two subset sums
modulo \(D\). Both are below \(D\), since the selected
total is less than \(\Lambda\); hence the subset sums and
their indexing subsets are equal.

For a fixed record with \(j=|I(\pi)|\), all these instances
form a contiguous block in the permuted list, so at most
\(j!(M-j+1)!\) permutations share the record. This remains
true even if code syntax is repeated, since their named
positions are used in the counting. For \(j\) in the
displayed range
\[
 \frac{M!}{j!(M-j+1)!}
 =\frac{\binom{M+1}{j}}{M+1}
 \ge\frac{2^{M/(4B)}}{M+1}.
\]
The inequality follows by the product lower bound
\(\binom{M+1}{j}\ge((M+1)/j)^j\).
Thus an exponential in \(M\) is bounded by a fixed
polynomial in \(M,N,T\). Absorbing the powers of \(M\)
into half the exponential gives
\(M=O_B(\log(N+T+2))\). The small-\(M\) cases require no
counting and satisfy the same asymptotic bound.

It follows that \(\Lambda\le3^M(v_{i^*}+d)\) is polynomial
in the original presentation parameters. If \(\Lambda=V_*\),
then \(n<V_*+2d\), so the shortest pure yield already
provides the desired bound. If \(\Lambda=D<V_*\),
the positive period \(p_0\) exists and the earlier pure
periodicity gives a representative of length at most
\(p_0\le D\). This proves the pure-context upper bound.

### Finishing all types

A reset-context witness has a polynomial actual yield:
follow only the rank-one operands lying along the physical
hole spine to a rule with a non-\(a\) terminal on that
spine. Repeating a nonterminal on this chosen path can be
removed; fill every other operand by a least ordinary yield.
Its designated reset still lies on the hole path, independent
of those fillings, so the type is the desired constant \(y\).
Hence all rank-one typed pairs have short representatives.

For a ground typed pair, use the same normalized grammar.
There is at most one *influential ground child* at a rule:
an \(a\)-node (identity) passes its child, an applied
rank-one operand passes its ground argument if of identity
type, and otherwise its constant type or the terminal
constant determines the result without any ground child.
A leaf ends the chain. Follow these influential ground
children in any derivation of the desired type and delete
repeated pairs (ground symbol, state). This retains an
actual yield of the required type and bounds that chain
by \(2N\). At a constant-producing rule all ignored
operands may be replaced in the derivation by ordinary
least yields: if the operator is a used reset context,
retain just that operator's reset type. These replacements
leave the root type intact and are still derivations from
the original ground nonterminal, so have its desired
distribution. Now replace the retained context operands
on the chain by their polynomial-size equal-distribution,
equal-type representatives. Congruence and type preservation
ensure that the result still represents the ground typed
pair. Its total size is polynomial. Theorem 3.5 and the
text-learning proposition give the claimed evidence bounds.

**Scope of the lift.** The side-branch splice is handled here,
rather than quotienting frame syntax by observed sibling value.
The single reset colour is used in seed cancellation, in comparing
each nearby heavy-node shortcut with the one-seed substitution,
and in the period-cancellation argument. No claim for U2
in its full two-colour or negating form follows from this proof.

## U2: reduce the missing upper bound exactly to pure context reps

**PROVED reduction; the pure part is CONJECTURE.** This reduction
allows arbitrary branching constants of either colour, and the
unique unary permutation may be identity or negation. It is not
a claim that all original typed thickness parameters are small.

Use the same normalization as above and let \(N,B,T\) have the
same meanings. Assume provisionally that every reachable pure
rank-one pair has a polynomial-size distributional representative
of its own permutation type (for negation, even and odd are the
two cases). Then every reset-type context also has a polynomial
representative, as follows.

In a derivation of the required constant map from a rank-one
nonterminal, locate the first non-\(a\) terminal on the hole
spine. Follow the derivation operands contributing this
particular spine terminal. Every ancestor on the resulting
derivation path is a rank-one operand lying on the physical
hole spine, and its value is reset because the distinguished
terminal is on its hole path. Before that operand on the
expanded spine, every contributing context operand must be
pure; afterwards and off the physical spine the type of any
operand is immaterial to the final map. The latter assertion is
literal for a constant branching operation: its value is fixed
regardless of side-tree values or of its continuation value.
Delete a repeated pair (nonterminal, constant-map value) along
the distinguished path, replacing the upper subderivation by
the lower one. The map is retained, the first-reset path is
still valid, and there are at most \(2N\) nodes after repeated
deletion. Replace every ignored operand by an ordinary least
yield; the pure prefix operands and designated reset remain
as in the grammatical derivation. All changes so far retain
a yield of the requested type; because the pair is reachable,
this yield has the desired distribution. Now replace the
retained pure prefix operands by the assumed short pure
representatives. They are reachable pairs since the new actual
derivation can be put in an accepting reaching application.
Colour and parity are preserved at every replacement. The
congruence lemma retains the full distribution. Hence the
final representative, assembled from at most \(2N\) normalized
rules and \(O(BN)\) short operands, is polynomial.

For ground outputs the normalized derivation has at most one
influential ground child exactly as above, except that a
unary negation or a permutation context can flip its state.
Keeping the child state still keeps the parent's state.
Repeat the ground-chain shortening and context substitutions
above, deleting repeated (nonterminal,state) pairs and using
ordinary least yields at ignored operands. Thus proving the
polynomial pure-context representatives in the two-colour
setting suffices for all evidence claims.

### What exactly fails when the colours differ

In the seed argument, for identity \(a\), the two repeated
seed shortcuts at equal label have the same constant type.
For negation \(a\), choosing equal label **and** equal absolute
spine parity (among at most \(2N+1\) consecutive seeds) ensures
that the seed separation \(d\) is even, so moving the first
reset across \(a^d\) does not flip its colour. This repairs
the two-seed comparison alone: the first-only and second-only
yields then have the same type; the double-reset yield has
the first reset's type. It does not repair the next step.
The pure prefix \(a^{L_i}\) plus the fixed seed shortcut
\(\omega\) can give a different constant colour from
the short actual shortcut \(\omega_i\) of the ancestor
\(X_i\), even though the two objects share the same
grammatical application. Conjugating or padding *both*
by the same powers of \(a\) does not repair unequal constant
maps: an exterior permutation preserves their inequality,
and precomposing each constant with any permutation has
no effect. Applying a reset guard may make the combined
objects the same type but gives no cancellation back to
unequal-typed inner parts. Likewise an unrestricted period
argument cannot cancel two unequal-colour reset objects.

Directly merging the two reset types is **REFUTED** as a
reduction of substitutability; it can create extra same-type
shared applications.

* Identity case. With unary identity \(a\), constant-0 \(b\),
  constant-1 \(c\), and a literal leaf, encode the finite
  word language \(\{aa,bb,bc,cb\}\). It is canonically
  substitutable for sorts 0 and 1. Equal outer syntax fixes
  the factor length. At a nontrivial rank-one factor of
  length one, the three letters have different maps,
  and full words have only the empty two-sided context.
  For ground suffixes of length one, \(b,c\) have different
  values, while if \(a\) shares a value with one it does
  not share a one-letter accepting prefix with it.
  Length-zero suffixes are identical and whole trees
  have only the identity context in their distribution.
  Merging reset types would identify \(b,c\), which share
  the left context \(b\), with \(c\) on the left accepting
  \(b\) but not \(c\).
* Negation with a single literal reset. Use \(a\) negation,
  \(c\) constant 0, and a leaf of value 0. Encode
  \(\{aaa,aac,aca\}\). For sort 1, whole words have only
  the empty two-sided context; the length-two factors
  \(aa,ac,ca\) have respectively identity, constant 1,
  constant 0 maps, and the length-one letters also have
  distinct maps. For sort 0, the only equal-valued distinct
  length-two suffixes are \(aa,ca\), each occurring after
  exactly the prefix \(a\); one-letter suffixes \(a,c\)
  have different values, and whole trees again have
  only the identity context. Thus the language is in
  the correctly typed monadic class. After merging reset
  maps, \(ac,ca\) share prefix \(a\) and empty suffix, but
  only \(ac\) fits the context with empty prefix and
  suffix \(a\). This violation occurs without a second
  literal reset symbol.

These examples and the algebraic obstruction refute only
the naive coarsening/transfer, not the U2 or T2 polynomial
bounds. Neither a polynomial same-distribution bound for
the remaining pure pairs nor a contrary exponential target
family has been shown by this argument.
