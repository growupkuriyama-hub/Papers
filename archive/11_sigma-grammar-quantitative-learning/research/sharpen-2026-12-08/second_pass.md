# 追加の証明監査：鋭化、一般化、圧縮

本文の依頼分とは別の研究記録。以下の各証明は、仮定と射程を限定して
数学的に検算した。既知文献との重複や人間による査読は未確認。今回の原稿に
入れず、特に **階数ゼロの DAG 上界**を次の本文候補とする。

## 1. §3: one rule observation can also be a representative observation

Fix representatives `ω_x` as in Theorem 3.5 and put
`w_x=|ω_x|`. For a rule π with output x and ordered children
`x_1,…,x_j` put `t_π=c_π+Σ_i w_{x_i}`. Give its i-th
dependency edge weight `t_π−w_{x_i} ≥ 0`. Choose a multi-source
shortest-reaching forest from the initial pairs, breaking weight ties
by the edge count. Its predecessor relation is acyclic: the
(weight, length) pair strictly decreases along a predecessor. For
an initial state take the identity context. For each other state
compose its predecessor's context with that predecessor rule, taking
the specified child occurrence as the hole and its siblings as the
fixed representative values. Let `d_x` be its weight.

The original proof uses a representative witness `c_x(ω_x)` and
one witness for each rule. If x is not initial, its representative
witness is literally the rule witness for the chosen predecessor
edge. Multiple occurrences of the same nonterminal cause no ambiguity
because the edge specifies its occurrence. Thus the sample may
have at most `|R^h|+|I^h|` observations and total weight at most
`Σ_{π∈R^h}(d_{lhs(π)}+t_π)+Σ_{x∈I^h}w_x`. These are the same
witnesses as before, not a modified reconstruction operator.

If internal minima are acceptable, choose each productive pair's
lexicographic minimum (expanded size, derivation nodes), and one
root rule attaining that pair. Replacing any child by its own
minimum cannot improve the parent: it would contradict the choice
of the parent. Each child pair is strictly smaller than the parent
pair because size is additive and nonnegative, and the derivation
node count is strictly smaller. Choosing the representatives
recursively by the selected rules therefore attains all their
minima consistently. Then even the initial representative
observations equal rule observations, and `|K|≤|R^h|` suffices.
Do not assert this last simplification while retaining the
potentially exponentially smaller semantic thickness τ_rep.

For an existence bound, one may first quotient productive reachable
typed pairs by equality of sort, type and target distribution.
Every original derivation maps forward; conversely, induction using
distribution congruence proves every quotient derivation has the
type and distribution of its designated state, so it accepts from
an initial state precisely as required. One can then count quotient
states and deduplicated quotient rules. This is **not** an effective
distribution-minimization algorithm.

## 2. §6: a uniform polynomial subtree-DAG bound at parameter bound zero

No LG, affinity, or thickness assumption is needed. For a simple
ground-template grammar, keep the consistent internal minima and
one selected rule per productive reachable typed state as above.
At parameter bound zero, every operation grafts whole ground
subtrees into its fixed terminal template. Sharing those children,
each selected rule introduces at most C new terminal nodes.
Consequently all n_h representatives together have a single DAG
with at most C n_h nodes.

Use the characteristic-sample argument of Theorem 3.5 with those
representatives. Each rule observation adds at most C nodes for
its own rule and at most C per ancestor on a shortest (by number
of edges) reaching path, of length at most n_h−1. Off-path
representatives continue to share their original DAG. The ordinary
subtree DAG of that observation therefore has at most 2 C n_h
nodes, since the sharing just constructed already shares only
identical subtrees. The representative observations are rule
observations by the selected-rule identity above. Thus
the sum of the *individual* ordinary subtree-DAG sizes is at most
`2 C n_h |R^h|`, and the lock bound is at most
`2 C n_h (|R^h|+1)`. In an RTG, C=1. For a fixed observer and
fixed rule-arity bound, n_h and |R^h| are polynomial in the
presentation parameters.

This size argument alone does not prove a polynomial implementation on a DAG input (see item 7 for ordinary RTGs).
It does not extend to monadic templates: composing one-hole
contexts can create new nodes along already constructed spines.
The native negated-projection witness shows that the rank-one
failure is a real evidence separation even under subtree sharing.
Nor does it prove an expanded bound: with the trivial observer,
a complete r-ary ladder of depth d attains the raw ceiling
`(r^{d+1}−1)/(r−1)` at C=1 and μ=d+1, while its DAG has d+1 nodes.
This example has exponentially large thickness. The manuscript's
witness families, not this ladder, supply the small-thickness
expanded lower bounds. The one-observation-per-rule idea should
not be claimed as novel on its own.

## 3. §4: the exact saturation threshold and the actual local group

For S in LG, induce the *basic*-translation graph on mergeable
unordered distinct pairs. It is a DAG: a return preserving the pair
as a set has a square fixing the ordered pair. Let λ be one plus the
longest path length there (λ=1 if the graph is empty). Then λ is the
exact least positive length such that every product of that many
S-elements has minimum image size. If a product has bigger image,
trace a mergeable pair in its image backward through the expanded
basic factors; this gives a path of length at least the number of
S-factors. Conversely, a mergeable path of length λ−1 yields a
basic product with a mergeable pair in its image, so that image is
larger than minimum. If λ=1 the lower direction is automatic. For
an all-constant observer on at least three states, λ=1 even though
all unordered pairs are mergeable. Using λ preserves the existing
spacing proof.

If I is a minimum image, restrictions of S¹ maps preserving I
form a finite permutation group P_I. A bridge Q:I→J from an S¹
word onto another minimum image has an inverse realized by a word:
choose W of image I, so W|J:J→I is bijective by nonmergeability;
`Q^{-1}=(WQ|I)^{-1}W|J`, where the permutation inverse is
realized by a power. These bridges imply all P_I are conjugate.
In the spaced-product proof, the baseline prefix Q_i and the
alternative prefix Q_{i−1}b_i are bridges between I_i and I_0.
Hence `d_i=Q_{i−1}b_i Q_i^{-1}` belongs to the *actual* local
group P_{I_0} in each row. The threshold can use D*(P_I^ν),
not just D*(Sym(ρ)^ν). For instance a lone idempotent of rank
ρ can have arbitrary ρ but P_I trivial.

A further finite overapproximation keeps row correlations: form the
semigroup of simultaneous basic path rows with fixed siblings taken
from the k-variable term functions (even nonlinear ones may be
included). Smaller output sorts pad the rows by ignoring the extra
parameters. The semigroup is contained in the direct power of S,
contains diagonal S by realizability of ground values, and has all
minimum component ranks ρ simultaneously. Applying the same bridge
proof to this semigroup gives its actual local group in place of the
direct power. The relevant finite term functions can be saturated
under the observer operations. In the unary case, tuples are
diagonal, so this removes the artificial row exponent. None of
these refinements assumes that differently chosen alternatives
give the same permutation; it is their normalized differences
that lie in one group.

## 4. §4: count marked vertices without multiplying two global maxima

This is a further proof route, separate from the unchanged
κ-bound formula requested for the manuscript. Expand all positive-size
baseline contexts to physical terminal trees, keeping each marked
context's owned terminal region (excluding the external arguments).
These regions are pairwise disjoint. The root of each such region
is a terminal and is marked. Keep the physical tree spanning all
these roots, and suppress the initial unmarked stem if convenient.

Charge each mark at its root unless its own region contains
a branch of the spanning tree. In that case charge the first such
branch. This first branch is unique and lies on every continuation
within the span from that region's root to another marked root:
before it, the spanning tree has only one descending edge, and
an earlier span exit would already be a branch if another
descendant reached the indicated branch. Charges remain distinct
since owned regions are disjoint.

On any root-to-leaf path to a marked root, choose one off-path
original mark at every physical branch, and choose each nonfinal
on-path mark whose region contains no span branch. There is one
switch per branch or charged unary vertex. An off-path switch
changes only the basic translation at its attachment; different
attachments have disjoint off-path subtrees. An on-path switch
changes the single composite contribution through the traversed
parameter of its marked region. It has no other chosen mark in
its fixed side arguments, since any such mark would force a span
branch in that owned region. The two kinds of switches therefore
give independent path factors as in Lemma 4.6. The on-path
baseline passes through a terminal, and each branch baseline is
a basic translation. Thus H or more events would contradict full
sensitivity. Contract all uncharged unary vertices. The remaining
tree has branching at most Δ, every internal vertex is an event,
and each leaf is charged. Its height in edges is at most H−1,
so its total vertices, hence the marks, number at most
`1+Δ+⋯+Δ^{H−1}=(Δ^H−1)/(Δ−1)`. This avoids multiplying
the height and width of the marked-ancestor order independently.

## 5. §6: rank-zero cancellation for ordered products in nonabelian groups

Let A be the finite realized carrier inside a group B, possibly
infinite and not assumed abelian. Suppose each terminal operation
restricts an ordered product
`c_0 φ_1(x_{π(1)}) c_1 ⋯ φ_j(x_{π(j)}) c_j`, with each φ_i
an endomorphism and each input using exactly one position. Linear
polynomials retain this form, by substitution and distribution
of endomorphisms over ordered products. Absorb the fixed constants
into adjacent factors. Normalize the product by the baseline
prefixes as in Lemma 4.6. A switched product equals the baseline
exactly when its normalized increments multiply to 1 in their
order. Full sensitivity thus implies κ₊≤D*(B) for finite B.

More generally, the m+1 outputs obtained by switching successive
prefixes of the m variables in ordered-product order all lie in A.
If two outputs were equal, their normalized prefix products would
be equal and the intervening nonempty interval would multiply to
1, contradicting sensitivity. Thus κ₊≤|A| without requiring B
finite. The class strictly extends abelian affine multiplication:
a nonabelian group law, if transported into an abelian affine
binary operation via an injective encoding, would satisfy
η(xy)=η(x)+η(y) after centering at the identity (derive by
setting one input to the identity), forcing commutativity.
For S₃ multiplication plus a reset and all elements ground
realizable, the translations include a permutation and a constant
and are not LG, while κ₊=4: the upper bound comes from the six-element
ordered calculation and a product-one-free length-three sequence
gives equality. The ordered-product argument does not apply to
general higher-sort composition with independently varying maps.

## 6. Exact instance constant

See [the finite-automaton proof](exact_cancellation.md). It computes
the exact positive-base cancellation number, or proves it infinite,
from the tables of a fixed bounded signature and observer. The
companion regression recovers κ₊=2,3,4,5 for cyclic addition and
κ₊=∞ for Boolean AND with both leaf types present. This is a
different objective from a simple uniform algebraic criterion,
and it does not decide polynomial *semantic* evidence for arbitrary
fixed signatures.

## 7. §6: positive-text learning of RTGs directly from subtree DAGs

For the **ordinary RTG signature**, not general monadic templates,
a quotient closure gives polynomial updates on compressed input and
no repeat in a lock. The transition closure is a typed version of
Fernau, *Learning Tree Languages from Text* (2007), §6, Algorithm 6.1.
The compressed representation/evidence analysis is the claim here;
do not attribute the transition-closure idea itself to this work.

Intern each observed ground-subtree DAG by symbol and ordered child
IDs, and evaluate the observer bottom-up. Start with its literal
transitions and final states for the observed roots. Iteratively merge
classes (i) of equal-typed observed roots, (ii) of outputs of two
transitions with the same symbol and identical ordered child classes,
and (iii) of equal-typed children at the same coordinate of two
transitions with the same symbol, same output class and identical
sibling classes. Rule (ii) also preserves type by homomorphism.
For any typed-substitutable target containing the data, every merge
preserves equality of types and target distributions. In (i) use the
identity context. In (ii) use congruence. In (iii) choose a successful
outer context of the first output, which also accepts the second;
replace the latter's siblings by the former's (already equal by
distribution) so the two chosen operands share the resulting
context. Every original subtree has an accepting context in the
data, and all states have an original subtree representative.
This inductive invariant and congruence prove soundness of all runs
of the quotient, including the initial acceptance test by identity.

Closure (ii) makes the final quotient deterministic bottom-up on
its recognized subtrees. If equal-typed trees share an accepting
context, follow their two runs through that context. The final
states have the same type by homomorphism and agree by (i).
Induct down the hole path using (iii): siblings have identical
states by determinism, and corresponding path children have equal
observer types by homomorphism. At the hole the two states agree,
which gives equality of distributions. Thus the quotient itself
belongs to the typed-substitutable RTG class. It contains all
seen positives by literal derivations.

Each proper merge reduces the number of DAG classes, and tests
on pairs of stored transitions take polynomial time in the
compressed sample size (no root-to-leaf address enumeration).
Bottom-up membership on a query DAG is polynomial as well. Update
on rejection only, using the seen data at that update. At any
point the hypothesis is substitutable, sound, and contains all
seen positives (including those since the last update). Once it
contains a characteristic sample K for the manuscript's operator,
soundness of that operator on this substitutable hypothesis gives
L = Lop(K) ⊆ H ⊆ L. No later positive can change the hypothesis.
Any listing of K is therefore a syntactic lock; the total
compressed length is bounded without a repeated example. Together
with item 2 this yields polynomial compressed-prefix updates and
polynomial ordinary DAG evidence for ordinary RTGs independently
of the observer. Neither the determinism argument nor the
address-free closure carries over to general context templates.

### Further checks and limits

The [detailed algebra notes](deeper_sharpening.md) give the full
mark-span and minimum-image arguments. The mark-span finite regression
checks 461,871 ownership and mark assignments on ordered unary/binary
trees through seven vertices; it does not replace the path proof.
When ρ=|A| no guard blocks are needed, so one can take H_ν
equal to D* of the actual row group. When ρ=1, λ+1 eligible
positions suffice: keep the first λ in composition order at baseline,
so that the left prefix is constant in every row, and switch only a
later position. In the group-word proof for |A|, left cancellation
suffices if comparing prefixes: cancel their identical switched
prefix, then prepend the original baseline prefix to show that
the intervening interval alone leaves the output unchanged.
Right cancellation suffices dually for suffixes. The finite
D* bound still refers to an ambient group.

A separate AI re-audit of items 2 and 7 confirmed the need for a
consistent multisource forest and for retaining every quotient
transition as a literal observed transition retagged by its current
classes. It checked all three merge invariants and the no-repeat
lock argument. Fernau (2007), pp. 363–365, already indexes transitions
by distinct subtree signatures and uses the three conflict types.
Do not claim DAG-aware quotienting itself as novel. The quantitative
point is the bound from arbitrary grammar presentation to compressed
evidence and the explicit compressed-prefix/monadic separation.
See [Fernau, Algorithm 6.1 and Theorem 6.5](https://www.numdam.org/item/10.1051/ita%3A2007030.pdf#page=14);
Theorem 5.1 gives the original transition-witness precedent.
