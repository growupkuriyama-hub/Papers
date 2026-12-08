# Exact cancellation by a finite maximization problem

**Status: proved below for a fixed finite observer and fixed parameter
and rule-arity bounds. Research note, not part of the manuscript.**
This gives the exact constant, rather than the uniform estimate in
Theorem 4.7. It is not asserted to give an efficient uniform algorithm.

## Finite operations and realizable types

Use the finite sorted canonical type algebra. For each allowed profile
`j_1,…,j_q → j_0`, q ≤ b, regard an operation table as a function on
`B_{j_1} × … × B_{j_q} × A^{j_0}` with values in A. Enumerate the
tables of template subtrees by saturation with a mask recording which
of the q operand marks and j_0 output parameters have been used.
A parameter is a leaf. Terminal operations combine child tables with
disjoint masks. At an operand node Y_i, evaluate the selected function
in B_{j_i} on its child values, require disjoint masks not already
containing i, and mark i used. Keep only complete masks at the root.
There are finitely many masks and functions; induction by subtree
height gives completeness, and each generated row table and mask is
realized by its recorded subtree. The full mask enforces simple
(linear, nondeleting) syntax. The same construction with only
parameters, with a flag recording the use of a terminal, computes B_j
and the realized positive-size base types. No enumeration of infinite
syntactic templates is needed. For ordinary RTG take just its finite
terminal tables.

## Configurations as finite-state terms

For every sort use states (p,U), with p the baseline value and U the
set of values attained under a **nonempty** switch set in the subtree.
A constant leaf of type p has state (p,∅) and weight 0. A variable leaf
with allowed base a and alternative b has state (a,{b}) and weight 1.
At an operation f applied to child states (p_i,U_i), the baseline is
f(p_1,…,p_q). To compute U, take the union over i of the f-images of
products whose i-th coordinate is U_i and all other coordinates are
{p_j}∪U_j. Keep even occurrences of the baseline in U; comparing only
argument tuples distinct from the baseline would be incorrect because
a nonempty switch may return a child to its baseline. The rule weight
is the sum of its child weights. Rename each variable leaf by its
address: occurrences denote independent switches and the expression
is a linear polynomial. Induction gives precisely the baseline and
all nonempty switch outputs. The accepting states are those with
p∉U in any result sort; the accepted weight is the number of variables.

## Exact optimization and detection of infinity

Regard those transitions as a finite weighted regular tree grammar,
with outputs the states, terminal rules for constants and variables,
and nonnegative weights. Compute productive states, and those with
some derivation of positive weight, by Boolean saturation. Draw a
dependency edge from a rule output to each child when all siblings
are productive; mark the edge positive if some sibling can have
positive weight. Use nodes reachable from productive accepting
states and preserve distinct rule occurrences when classifying edges.

A reachable directed cycle containing a positive edge gives unbounded
weight by repeatedly plugging the cycle's one-hole derivation into
itself, filling the marked sibling with a positive derivation and
all other siblings with any productive derivations. Conversely, if
there is no such cycle, a repeated state on a successful root-to-leaf
path has zero weight in the intervening one-hole derivation. Otherwise
one of its off-path siblings would witness a positive edge on that
cycle. Replacing the upper occurrence by the lower removes nodes and
preserves weight. Thus every attainable weight has a witness with at
most the number of automaton states along each path. A finite
height-bounded maximum, computed by dynamic programming, therefore
gives the exact maximum accepted weight. Add 1 to obtain the
positive-base cancellation constant (1 if no positive-arity
configuration is fully sensitive).

This distinguishes cancellation of this *particular* typed algebra
from the worst-case permutation and branching estimate. It does not
identify the semantic positive-evidence boundary: grammar-internal
typed thickness can be strictly more expensive than semantic
representatives. It also does not replace the structural local-group
theorem, whose criterion is much smaller and independent of the
large lifted tables.
