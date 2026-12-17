# Gate A: two-state non-LG/noncyclic cases

**PROVED (semantic reduction).** Let \(A=\{0,1\}\), and use actual
ground realizations of each state (ontoneness). Every one-hole frame
is an identity, a flip, or a constant. Composition with a constant
is constant; every permutation has positive identity power. Hence
\(S\notin\mathsf{LG}\) iff both a permutation frame and a constant
frame exist. The identity is the only bad local identity. By the
stage-one pair result, its fibre is noncyclic iff either there are
two distinct unary permutation symbols or a nonconstant branching
symbol. Indeed a nonconstant Boolean function changes along a cube
edge, giving a permutation slice, and repetition of a positive
identity context gives infinitely many ground realizations of
every state. Varying any sibling then gives two equal-action
distinct frames; their equal-length identity powers do not commute.
If branching symbols are all constant and only one unary symbol
is a permutation, all positive identity contexts are powers of
that symbol or of its square.

## Exhaustive algebraic decision tree

1. **At least two unary permutation symbols.** Choose any constant
   frame. If a unary constant symbol exists and a leaf or unary
   permutation image of a leaf has the opposite value, stage-one
   synchronized run codes apply. If a true branching constant
   symbol has an opposite leaf in the same sense, the constant
   branching reset construction applies. In particular these
   exhaust the case in which all branching operations are constant:
   if there is no unary flip, onto-ness forces an opposite
   leaf/constant value among the constant symbols unless two values
   already occur as leaves. A constant frame obtained only by fixing
   some arguments of a nonconstant symbol is **not** automatically
   a constant terminal for these proofs.
2. **A nonconstant branching symbol occurs.** Classify each such
   symbol by its Boolean polynomial over \(\mathbb F_2\).
   - Exactly one essential variable: the operation is a projection
     or negated projection on that coordinate. A second coordinate
     provides a binary projection minor. Its inactive-coordinate
     hole gives constant slices, while the active-coordinate hole
     gives a permutation.
   - At least two essential variables, affine: fixing all but two
     active coordinates gives XOR or XNOR. A constant can come from
     a different operation, or an inactive coordinate of this
     higher-arity symbol. With all coordinates active its basic
     translations are all permutations.
   - Nonaffine: a nonzero second difference exists on a square of
     the Boolean cube. Fixing the other arguments to the square
     yields a binary operation with odd weight (one or three ones).
     Such a table is either AND/OR, NAND/NOR, or one of the four
     polarized implications. This is because every two-variable
     Boolean polynomial is \(c\oplus\alpha x\oplus\beta y\oplus dxy\);
     \(d=1\) exactly when its four outputs have odd parity.

These tests are finite and cover every arity. A binary minor is a
*two-hole term*, not a named binary symbol. Its fixed siblings can
have arbitrary arity, shape and realization complexity. Reducing
the **evidence theorem** to finitely many named binary signatures
is not justified without a syntactic transfer theorem.

## Named binary or unary situations (partial coverage)

Table codes use order \(00,01,10,11\).

| Semantic situation | Named binary table(s) or source | Status at this checkpoint |
|---|---|---|
| No nonconstant branching, at least two unary permutations | reset unary or actual constant branching | PROVED stage one, synchronized run and constant-branch methods |
| Projection | 0011, 0101 | PROVED for actual projection of arbitrary arity, including only one literal leaf value; see proofs/essential_projection.md |
| Negated projection | 1100, 1010 | PROVED for arbitrary arity, including a single leaf; see proofs/essential_projection.md |
| Symmetric nonaffine with diagonal flip | 1110, 1000 | PROVED: NAND/NOR, Thm 7.5; onto one-leaf cases and fresh-root transfer as above |
| Polarized implications | 1011, 1101, 0010, 0100 | PROVED: each has a suitable one-leaf onto case; Thm 7.5, reflection/conjugacy, then fresh-root transfer |
| AND/OR | 0001, 0111 | PROVED with separate anchor family or unused depth-one anchor from stage one; exactly two leaves and no such anchor pending |
| XOR/XNOR and unary reset | 0110, 1001 | PROVED for affine terminal of arbitrary arity with at least two active slots and an actual unary constant; see proofs/xor_reset.md and xor_padding.md |
| XOR/XNOR without a unary constant | 0110, 1001 | If a nonaffine named binary symbol already gives a proved witness use it; true constant branching reset is now PROVED by proofs/xor_branch_reset.md; affine dummy-slot reset proved in proofs/xor_same_symbol.md; nonaffine interfaces remain |
| Higher-arity versions of any nonconstant case | padded minor, named symbol absent | Framed more general; no unrestricted transfer. Fresh-leaf interface slice in proofs/padded_minor.md |
| Constants | 0000, 1111 | Not a source of permutation; accounted for above as reset providers |

Corollary 7.9 applies to a literal subalphabet with restricted
observer algebra: nondeletion forbids other symbols in accepted
decompositions. It does not identify a fixed sibling with an
unused terminal, or turn a hole in a side tag into a literal
binary cut. Leaf inflation applies to a unique artificial leaf
replaced by a depth-one tree with genuinely fresh root; it
does not justify adding a fresh name for the \(F\)-minor.

**Gate A.** The semantic list is finite and complete. The
syntactic lower-bound reduction is partial: arbitrary padded
frame realizations, relative-anchor cases, and some reset
interfaces are not reduced to the named binary proofs.
