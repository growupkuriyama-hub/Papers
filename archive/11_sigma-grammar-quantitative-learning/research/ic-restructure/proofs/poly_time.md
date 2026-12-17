# Step 6: polynomial reconstruction on expanded trees

**Status: PROVED.** Self-contained implementation theorem for the exact
operator of the baseline, with explicit polynomial-size covers. The
result does not assume LG. The quantitative benefit of LG is the
existing polynomial bound on expanded characteristic evidence.

## Statement and encodings

Fix a finite ranked alphabet `Gamma` with a leaf, parameter bound
`k >= 0`, and number-of-operands bound `b >= 1`. Use the baseline
signature of linear nondeleting templates over `Gamma` with at most
`b` operands, parameters numbered and occurring exactly once, and
canonical finite observer typing. Explicit ranked ordered trees and
templates are represented by labelled nodes (not by DAGs/SLPs). Then:

1. The finite substructure, operation, and function-context covers can
   be chosen to be constructible in polynomial time in the expanded
   size of a single observed tree.
2. The baseline reconstruction operator for these covers, including
   its explicit hypothesis grammar, can be computed in polynomial
   time in total expanded sample size (including the empty sample).
3. For an arbitrary explicitly presented simple grammar in this
   signature, membership of an expanded tree is decidable in time
   polynomial in the grammar encoding and the tree's expanded size.
4. With these covers the baseline text learner runs in polynomial time
   per example as a function of expanded text-prefix size, and its
   total running time up through any given finite prefix is also
   polynomial in that size. It TxtEx-identifies the nonempty class.
   On LG observers it has the prior polynomial characteristic-evidence
   and locking-size guarantees, now with these running-time bounds.

The constants in the exponents depend on `k,b`. One can keep the
finite observer fixed, as in the conjecture in scope. The structural
enumeration needs no observer, and the typing tests would still be
polynomial for a supplied explicit operation-table observer when
`k,b` are fixed. There is no claim about compressed input, running
time in the target grammar size independent of the text, the arrival
time of characteristic evidence, learning from every sample of some
threshold size, or a learner knowing when it has converged.

## Extracting substructure values

For a tree `d` with `m` nodes, enumerate a root address, a list of
`j <= k` pairwise incomparable addresses below or at it, and a
bijection between those addresses and the parameter names
`x_1,...,x_j`. Extract the subtree at the root and replace the
subtrees at those addresses by the labelled parameters. Include the
whole tree with zero cuts and the single parameter obtained by
cutting at the root. Call the resulting sorted set `SUB(d)`. There
are at most
`m * sum_{j=0}^k m^j = O((m+1)^(k+1))` candidates before
deduplication. Every one is generated (its nullary template).

To see coverage, consider any ground term of value `d` and an
occurrence of one of its subterms with value `s` of sort `j`. Freeze
all other arguments along the path to the ground root; equivalently,
evaluate them and leave one operand of sort `j` unexpanded. The
result is a template `Q` of result sort 0 with one occurrence of that
operand, call it `Y`, and with no other operand symbols. Flattening
is valid by linearity and nondeletion: each fixed argument is a
terminal context, and the distinguished operand and all relevant
parameter occurrences survive exactly once through each substitution.
Thus `d = Q(s)`. At the unique `Y(u_1,...,u_j)` in `Q`, the
expanded tree is `s[u_1,...,u_j]`. The argument roots are pairwise
incomparable at the distinct parameter positions of `s`. Its
occurrence in `d` exhibits exactly the address data enumerated
above. If `s = x_1`, its root is the argument root, which is allowed.
The same argument applies to every object value of a derivation of
`d` in any simple grammar with this signature.

## Inverting one application by bounded interface markers

Fix an explicit candidate result `s` of sort `j_0`. Suppose there
was a template `F` with `n <= b` operand occurrences, of ranks
`j_1,...,j_n <= k`, such that its application to contexts
`c_1,...,c_n` gave `s`. To recover all possible such `F` in
polynomial time, use fresh unary marker symbols `E_i` (entry) and
`X_{i,l}` (exit at parameter `l`, for `1 <= l <= j_i`). Form a
marked expansion by evaluating `F` except that an occurrence
`Y_i(u_1,...,u_{j_i})` is expanded as
`E_i(c_i[X_{i,1}(u'_1),...,X_{i,j_i}(u'_{j_i})])`, where `u'_l`
is the recursively marked expansion of `u_l`. Terminals and
result parameters expand without changes, except for recursion on
their children. Erasing the markers by contracting unary edges
gives `s`. Exactly one of each listed marker occurs, including
when `c_i` is a zero-terminal identity. Thus the marked expansion
is obtained by inserting ordered chains of those labels on edges
of `s` (including the stem above the root). Edges ending in a
parameter of `s` are included. The attachment sites of the markers
need not be distinct.

Conversely, given an annotated tree, run the following deterministic
decoder, starting at its root:

- At a terminal or result parameter, preserve it and recursively
  decode each child.
- At an entry `E_i`, traverse its child, pruning each branch at a
  marker `X_{i,l}` (do not explore the child of that marker during
  this traversal). Before these cuts, any other kind of marker or
  any result parameter is an error. Require exactly one cut of each
  index `1,...,j_i`. The terminal region plus numbered holes is
  a context `c_i`. Replace the whole entry region by `Y_i`
  with its `l`-th child the recursively decoded argument below
  the corresponding exit.
- Reject an exit encountered in ordinary decoder mode. Also reject
  unless the decoded template has the specified result-parameter
  and operand profiles. With labelled markers this is a finite
  syntactic validation; one may additionally re-expand and compare
  with the annotation.

For rank zero the entry consumes a terminal-only ground tree, with
no cuts. For an identity context the entry has an exit as its sole
child and the traversal consumes no terminal. Nested operand
occurrences are decoded in their argument branches, not inside the
terminal region of an operand value. By induction on the unexpanded
template the decoder recovers every genuine annotated application,
including permutations in the order of result parameters and of
operand arguments. Any successful decoding yields an actual
factorization, by the inverse expansion (no observer needed).
The search enumerates all profiles of length at most `b`, a
constant number, and at most `b(k+1)` individually labelled
markers. A tree of size `|s|` has `|s|+j_0` edge/stem sites,
so there are
`O((|s|+k+1)^(b(k+1)))` possible placements and internal orders,
absorbing a constant factorial. Each decoding costs polynomial
time in `|s|+1`.

### The three covers

Set `FUN(d)` to the union of templates decoded by this inverse
enumeration for all `s` in `SUB(d)`. For an operation in a
ground term whose value is `d`, the operation at that occurrence
has result in `SUB(d)`; its arguments and actual result furnish
a genuine annotation. Thus the reconstructed set contains every
required application symbol. The number of candidates before
deduplication is
`O((m+1)^((b+1)(k+1)))`.

Set `CON(d)` to the unary templates decoded by this inverse
enumeration for `s=d` and include the identity of sort 0. Here
unary means one operand, potentially with up to `k` parameters;
the result is always sort 0. Every induced function context of
a decomposition of a ground term of value `d` flattens to one
of these templates, witnessed by the subterm value at the hole.
Distinct syntax representing the same context function is harmless:
the operator checks the values of the function on examples and
makes no equality test on functions. There are
`O((m+1)^(k+1))` context candidates. All covers are constructed
from well-sorted trees/templates of at most `m` terminal nodes
(apart from fixedly many holes and symbols). Normalize representations
with ordinary syntax equality on numbered ranked trees and templates.

## Reconstruction, membership, and text updates

For data set `D`, use the unions of the three covers over its
examples, so covers grow monotonically. For each same-sort
candidate pair in `SUB(D)` compare their finite type tables,
then apply each compatible context of `CON(D)` and test if both
ground results occur literally in `D`. Store successful pairs as
edges, and take connected components to implement the exact
equivalence closure; initials are the components of examples.
Each context evaluation is linear-size substitution, and the
maximum generated output size is bounded by the sum of context
and argument terminal sizes. Computing the canonical types takes
a bottom-up evaluation for each assignment to the at most `k`
parameters. For each available template with `n <= b` operands,
try all tuples of compatible candidate arguments (including the
unique empty tuple). Evaluate once and add the specified quotient
rule if the result is literally in `SUB(D)`. The explicit product
has polynomial size for fixed `b`; grammar symbols can be
canonically encoded using the least syntax representative in
each component and the output rules deterministically sorted.
All tests are finite and structural. This is exactly the baseline
set-driven operator, not an approximation.

For membership in an arbitrary grammar `G` of the signature,
use the finite universe of pairs `(X,s)` for a nonterminal `X`
and compatible `s` in `SUB(d)`. Starting from the empty set,
repeatedly scan every rule and every candidate tuple for its
children; add `(X,s)` if all child pairs are present and the
rule evaluates to `s` in `SUB(d)`. Nullary rules have no child
premises. Soundness follows by induction on insertions. If
`G` derives `d`, all values in that finite successful
derivation lie in `SUB(d)` as proved above; induction on the
derivation puts each corresponding pair in the fixed point.
Hence membership is exactly the presence of `(I,d)` for some
initial `I`. There are at most `|N_G| * |SUB(d)|` successful
insertions, and each scan tries a polynomial number of
candidate tuples because `b` is fixed. Cyclic rules and
zero-cost identity steps do not affect the finite saturation
bound, nor require a derivation-depth assumption.

In the baseline text learner, store the set observed so far,
the last hypothesis, and the one-time repetition flag. Use
the membership algorithm and the prescribed update rules.
A stored hypothesis was reconstructed from a subset of the
current prefix's set of examples, so its encoding is bounded
by the same polynomial in the total size of the current
prefix. The membership test and possible reconstruction
therefore take polynomial time in that prefix size. Each
datum has at least one terminal node, so the number of time
steps in a prefix is at most its total expanded size. This
also gives the cumulative bound. Soundness, TxtEx convergence
and the locking construction follow from the baseline
reconstruction and text-learner proofs. For LG, the baseline
shortening, canonical-lift and characteristic-sample theorems
give the evidence bounds; no additional observer-specific
restriction is used by the algorithm.

## Scope and prior work

The baseline points to Kasprzik and Yoshinaka, *Distributional
Learning of Simple Context-Free Tree Grammars*, ALT 2011,
pp. 398–412, DOI [10.1007/978-3-642-24412-4_31](https://doi.org/10.1007/978-3-642-24412-4_31),
Lemma 3, for bounded-rank stub/environment enumeration under
their conventions. The publisher's public abstract confirms
that decomposition of trees into substructures and remainders
is their framework; the publicly visible publisher chapter page
does not give the lemma text. The proof here is self-contained;
it does not invoke that lemma or claim novelty for polynomial
tree-decomposition as such. Its explicit purpose is to connect
the baseline's exact template-closed, finite-typing reconstruction
and membership routines with the independent LG evidence
guarantees, while treating coincident boundaries and zero-cost
templates. No assumption from unpublished 02-v3 or Paper #1
is needed for this implementation theorem.
