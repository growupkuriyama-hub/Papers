# Beyond affine signatures: exact expanded-size boundaries

**PROVED.** Fix an onto two-state observer and parameter bound one,
and fix an operand bound of at least two. Suppose either

1. the maximum terminal arity is at most two; or
2. each observer value is named by a literal leaf (with no restriction
   on the fixed terminal arities).

Then polynomial **total expanded** characteristic evidence and
polynomial **total expanded** semantic locking evidence are possible
exactly when the positive translation semigroup is local-group or
the non-LG observer is cyclic. The leaf-only, empty-semigroup case
is understood separately and trivially. In negative cases there
are presentations with polynomial size, ordinary thickness and
maximum template cost, with one forced tree of exponential
expanded size in the construction parameter. Do not replace
“expanded” in this result by “ordinary subtree-DAG.”

## Proof map

The LG upper is in Paper 11. The complete cyclic upper is
[the compact proof](upper.tex), and the entire affine lower side
is [the compact construction](lower.tex). These results do not
require either extra assumption above.

If a nonaffine terminal occurs, its Boolean multilinear polynomial
over \(\mathbb F_2\) contains a monomial of degree at least two.
A mixed derivative in two coordinates of that monomial is
nonzero (remaining monomials are distinct), so some assignment
to the other coordinates yields a nonlinear binary minor.
The resulting table is one of eight odd-weight tables:
AND/OR, NAND/NOR, or the four polarized implications, up to
reflection and simultaneous renaming of the two observer values.
Some coordinate slice is a permutation and some is a constant:
without the first all transitions would be locally constant,
and without the second all derivatives would be constantly
one, giving affine parity. These are non-LG/noncyclic cases.

**Both state values named.** Choose each fixed sibling of the
minor to be an actual literal leaf. For AND/OR, use
[the direct partial-algebra proof with protected atoms](and_literal_minor.md).
For NAND/NOR, use the [shifted-cut padding proof](transfer.md)
over either source leaf and with the other leaf allowed in pads.
For implication, with polarity renamed as needed, use a leaf
of value one for its tags and a distinct literal leaf of value
zero for the anchored private marker; this is the fresh-anchor
case of the same transfer note. Literal leaves introduce no
nontrivial pad-internal comparisons. Thus every nonlinear minor
gives a native exponential expanded lower; the NAND and
implication transfers also preserve their stronger DAG lower.

**Maximum arity two.** Here the binary table is an actual
terminal. For NAND/NOR or implication use the baseline native
case and the one-leaf fresh-root inflation from Stage 1 if its
selected leaf value is not literally named. The fresh root is
available as in the proof of opposite value by a smallest tree
(if the named leaf already generates both states under the one
binary operator, no inflation is needed).

For AND/OR, if both literal values exist the binary proof applies.
Otherwise let \(a\) denote a leaf of the sole named value \(v\).
A smallest ground tree of value \(1-v\) has a root \(J\) with
all children of value \(v\). The idempotent diagonal of AND/OR
forces \(J\ne F\), so \(J(a,\ldots,a)\) is an actual distinct-root
witness for the missing state. Amend the direct partial algebra:
give \(a\) a reserved state \(A\), give \(J(a,\ldots,a)\) a second
reserved state \(B\) by its sole \(J\)-transition, and make the
\(E_{0,0},E_{0,1}\) atoms by combining the corresponding equal
reserved states with \(F\). The order is
\(A<B<E\text{ levels}<T<C\text{ levels}\); no transition returns
from a count or active state to a reserved state. Every \(J\)
frame is singleton, and any nonempty path from either reserved
state starts with a singleton transition. Thus the direct
partial-action proof is unchanged; its good expanded tree
still doubles at the active levels. The synthetic constructor
is a fixed ground template and costs a constant. No additional
symbol is used in the target.

## Frontier left open

For exact two-leaf AND/OR the new proof forces an exponential
expanded tree, not a large ordinary subtree DAG. It rules out
polynomial expanded evidence, **not** a possible polynomial DAG
evidence theorem. The direct homogeneous-comb obstruction is
about a particular route to large DAGs, not a full upper
bound. The arbitrary-signature expanded dichotomy with only one
literally named value and high arity is not proved by this
map, since a semantic binary face may require nonleaf ground
realizers outside the safe padding cases. The universal
DAG-strengthened T2 therefore remains open.
