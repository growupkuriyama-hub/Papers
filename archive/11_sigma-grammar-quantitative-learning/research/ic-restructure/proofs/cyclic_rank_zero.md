# Rank-zero bounds under syntactic cyclicity

Use the syntax-labelled pair-graph criterion from the companion note.

## No relative conjunctive context

**PROVED.** Suppose a binary linear context \(J\) has the relative
conjunctive property of baseline §6: on a nonempty invariant \(P\),
with \(\varnothing\ne Q\subsetneq P\), its value is in \(Q\) exactly
when both inputs are in \(Q\). Choose ground realizers \(t_+\) in
\(Q\) and \(t_-\) in \(P\setminus Q\). Put \(U=J(\Box,t_+)\),
\(V=J(t_+,\Box)\), \(R=J(\Box,t_-)\). The first two preserve both
classes of \(P\), while \(R\) maps all of \(P\) into \(P\setminus Q\).
The hole paths of \(U,V\) follow distinct children at the lowest
common ancestor of the two parameters, so their frame words are not
prefix-comparable and do not commute.

The minimal-rank idempotent argument of the pair-graph note works
without a fixed pair: replace \(U,V\) by their distinct equal-frame-length
powers, and take a minimum-rank idempotent \(e\) in their generated
transformation semigroup. Its image \(e(P)\) meets both classes and is
invariant under \(e\,h(R)e\); that map misses \(Q\cap e(P)\) there. A
permutation of \(e(A)\) restricts to a bijection on an invariant finite
subset, so \(e\,h(R)e\) is not a unit of \(eSe\). The same two powers
of equal-length sandwiches give noncommuting \(e\)-contexts. This
excludes the baseline rank-zero conjunctive construction on cyclic
observers without a finite census cutoff.

## Rank-zero thickness and evidence

**PROVED. Proposition.** Fix an onto finite tree observer and a fixed
rule-arity bound \(b\ge1\). Suppose that every idempotent \(e\in S\)
with \(eSe\) not a group has a cyclic \(C_e\) (vacuously so for LG).
Then the typed thickness of rank-zero simple tree grammars is
bounded by a polynomial in the number of nonterminals, ordinary
thickness, and maximum terminal-node cost. Thus characteristic data
for baseline reconstruction and semantic locking sequences for a
TxtEx learner are polynomial in the same parameters on the stated
canonically substitutable rank-zero class. These are expanded-tree
node bounds, so the same upper bounds apply to ordinary subtree-DAG
size. This is not an upper bound on the locks of every learner.

**Proof.** If \(S\) is empty, only nullary terminal trees exist and the
assertion is immediate (the only positive-arity rank-zero template
then possible is identity). Assume \(S\ne\varnothing\). Let
\(\rho=\min_{s\in S}|s(A)|\) and
\(M=\max(1,\#\{\text{mergeable off-diagonal ordered pairs}\})\).
Let \(B\) be the largest size of a ground tree that is the unique
realizer of its state, with \(B=0\) if there is no such tree. This
observer-dependent constant is finite since there are at most
\(|A|\) singleton ground fibres. Call a frame *large-sided* if one
ground sibling has more than \(B\) nodes. Replacing that sibling by
a different tree of its type gives an equal-action distinct frame.
Therefore no large-sided frame labels an internal edge of a
mergeable off-diagonal SCC by the pair-graph criterion.

*Path lemma.* A word with at least \(M\) large-sided occurrences
induces a minimum-rank map. Otherwise some map of rank \(\rho\)
merges two distinct points of its image. Trace preimages of those
points through the word in application order. They remain distinct,
and every intermediate pair is mergeable by the remaining suffix
followed by the chosen merging map. Every distinguished occurrence
crosses between different SCCs, but a directed walk in a
condensation on at most \(M\) vertices has at most \(M-1\) crossings.
This is impossible. Finally a minimum-rank image has no mergeable
distinct pair, since an additional merge lowers its rank.

*Cancellation.* Suppose the baseline ground path has at least
\(H=M+(M+1)\rho!\) distinguished positions. Each baseline frame
there is large-sided and has a prescribed alternative frame
supplied by an independent side-tree switch. Choose \(J=\rho!\)
positions with at least \(M\) unselected distinguished positions
before, after and between them. In composition order write the map
as \(W_0F_1W_1\cdots F_JW_J\), with \(F_i\) the chosen positions.
The \(W_i\) are unaffected by switches and have minimum rank by the
path lemma. Write \(I_i=W_i(A)\). For either choice of \(F_i\),
\(W_{i-1}F_i\) restricts to a bijection \(I_i\to I_{i-1}\): no
two distinct elements of \(I_i\) can merge, and both sets have
size \(\rho\). After fixed relabellings of all \(I_i\), denote
the baseline and alternate bijections by permutations \(a_i,b_i\).
For \(P_i=a_1\cdots a_i\), \(P_0=1\), the \(J+1\) prefix products
of \(P_{i-1}b_iP_i^{-1}\) have a repetition in a group of size \(J\).
Switch the corresponding nonempty consecutive interval among the
chosen positions. The normalized product is identity because the
unswitched normalized factors are identity. The composite is the
same as at baseline on all states: relabellings cancel, and the
rightmost map \(W_J\) takes all inputs into \(I_J\).

*Shortening.* For a realized nonterminal/type, choose a derivation
minimizing output size, then node count. No root-to-leaf path repeats
a nonterminal/type pair: replacing the upper subderivation by the
lower keeps the root type, does not increase output size by
additivity, and decreases node count. Such a path thus has at
most \(\mu=|N||A|\) nodes. Let \(C\) be maximum template cost,
\(\theta\) ordinary thickness, and \(T=\max(B,C+b\theta)\).
Call a node big if its output has more than \(T\) nodes. Big nodes
are ancestor-closed, again by additivity.

Take an antichain of big derivation nodes and freeze the rest of
the derivation. A rank-zero template uses every ground operand
exactly once, so expansion produces an ordinary terminal tree
pattern with one separate leaf mark for each antichain member.
Write \(\Delta=\max(2,\max_{f\in\Gamma}\mathrm{arity}(f))\).
If there are more than \(\Delta^{H-1}\) marks, the subtree spanning
them has a root-to-mark path with at least \(H\) branching vertices:
a tree after suppressing degree-one segments with branching depth
at most \(H-1\) has no more than \(\Delta^{H-1}\) leaves.
At each selected vertex choose a mark in one off-path child,
different vertices yielding disjoint off-path children. That
off-path child contains a big subtree, so its size exceeds \(B\)
and the baseline frame there is large-sided. Switching a mark to
an ordinary least yield of its nonterminal changes only the
frame at its own branching vertex (its entire off-path branch is
disjoint from the others). Cancellation switches a nonempty subset
while preserving the path map and hence the root type. Since each
chosen baseline output has size greater than \(T\ge\theta\), each
switch strictly decreases total size. This contradicts minimality.

Thus the big subtree has at most \(L=\Delta^{H-1}\) leaves,
at most \(L\mu\) nodes, and at most \((b-1)L\mu+1\) maximal small
subderivations attached below it. Its size is at most
\[
T+L\mu\bigl(C+(b-1)T\bigr),
\]
also valid when the root is small. This proves the claimed
polynomial since \(B,H,L\) depend only on the observer.
Representative thickness is no larger than typed thickness, so
baseline Thm. 3.5 and Prop. 3.6 give the learning assertions.
For arity zero the finite target simply consists of rule constants.
This also applies to ordinary RTGs. \(\square\)

## Remaining obstacle: monadic H(C)

**CONJECTURE (open).** The monadic upper bound for all cyclic observers
has not been established. The proof bounds a large *physical*
antichain of big choices; it does not bound a long chain of context
operands on a single physical spine. In fact the baseline Thm. 4.6
thickness example applies even to cyclic non-LG observers, using
binary composition of rank-one operands. It does not refute H(C):
a grammar forcing a long raw typed yield need not force a long
distributional representative or even define a language in the
canonically substitutable class.

The read-only comparison 02-v3 isolated-letter theorem and its
appendix use a CFG and a letter whose positive pure powers have
one type and whose mixed words have one type. Two repeated heavy
seed labels put the same short reset at different positions,
yielding commuting annotated codes; heavy-path substitutes of the
same mixed type give short codes; counting splices across CFG
yield intervals bounds representatives. Yet a tree context spine
has an alphabet of actual ground sibling trees, and a splice at a
rank-one derivation node can retain a plug at an off-spine cut, not
only two spine ends; a faithful analogue must record that cut too.
More basically, the type assumptions need not hold even at two
states: a single unary negation gives two pure power types, and
constant frames can give both states. Choosing two repeated seeds
at equal parity can fix a two-seed comparison but not comparisons
between an ancestor shortcut and a code of a different constant
colour. At three or more states the unique return word may use
several different frames, and exits from the cycle need not share
an induced map. The rank-zero results above do not depend on the
unpublished 02-v3 theorem. Neither a proof nor a counterexample
for full monadic H(C) is claimed.
