# Fresh-root leaf inflation (fixed-signature lower-bound transfer)

**PROVED.** Let the old signature have exactly one leaf (alpha) and
otherwise arbitrary positive-arity terminals. In an ambient signature
replace (alpha) by a fixed tree
[
D=g(a,ldots,a)
]
where (g) has positive rank, (a) is an ambient leaf, and (g,a) are
not among the old positive-rank terminals. Assume the interpretations of
the old positive-rank terminals agree and (h(D)) is the value assigned
to (alpha). Then leaf inflation maps any finite language canonically
substitutable at sorts 0 and 1 to a language canonically substitutable
at sorts 0 and 1 in the ambient signature. The observer carrier stays
the same. The source proof can use a hypothetical leaf: no additional
symbol is required in an inflated target.

**Proof.** Write (iota) for leaf inflation, also on contexts, leaving
the hole unchanged. It is injective and every tree in the image has a
unique decoding by contracting each occurrence of (D) to (alpha).
Use two address roles: exterior means the node is not strictly inside
an occurrence of (D) (its root counts as exterior); interior means
the node is one of its leaves. A ground accepting context's path
fixes the role of its hole: absence of (g) along the path means
exterior, occurrence of (g) means interior. At interior cuts the
only plug is (a). At exterior cuts the ground subtree is an inflated
old subtree, every accepting outside context is the inflation of an
old outside context, and distributions correspond exactly via decoding.
Evaluation of exterior ground objects and of inflated rank-one factors
agrees with the source observer, on the entire carrier for the latter.
This proves ground substitutability also when working over all ambient
contexts, because no other accepting context can occur physically.

Consider a shared sort-one application ((K,t)) of factors (Z,Z')
with equal canonical type. The start role in both completions agrees,
as it is determined by (K). Starting at an interior leaf forces the
identity factor. From an exterior start, a factor with an exterior
end is an inflated old factor; its hole path uses only old positive
symbols, and every occurrence from every start with this path stays
exterior (the zero-step identity is handled below). A factor ending
at an interior leaf has a (g)-node on its hole path and can only be
plugged by (a) in **any** accepting application, since such a path
must enter one fixed-arity copy of (D) and end at its child. For two
nonidentity factors these cases do not share a plug: an exterior
subtree always contains a copy of (D) and is never (a). When both
end exterior their distributions are translated old distributions
under ((K_0,t_0)mapsto(iota K_0,iota t_0)), and equality follows
from the old language. When both end interior the plugs are singletons.
Their completions at (a) have equal type and share (K); the ground
argument makes their outside distributions equal, proving equality
of the complete application distributions.

Finally an identity factor has type identity and includes both
exterior and interior applications. It could share an application
with a different inflated factor on the exterior if the old language
already equates identity and that factor. This cannot happen in any
finite nonempty tree language: equality with identity would permit
iterating the positive factor arbitrarily in a shared application.
Nor can identity share with an interior-ending factor, because at
an exterior start the plug of the identity is exterior, and at an
interior start only identity is possible. Thus the proof applies
as stated to **finite** languages. More generally the conclusion
holds when no old positive factor has the distribution and type of
the identity; the finite hypothesis will be used here. (square)

For grammars every occurrence of (alpha) in a template is replaced
by (D), with no change to sorts or operand arity. Cost grows by a
fixed multiplicative factor, and least sizes grow by at most that
factor. Output values do not change. Along a forced tree's old spine,
distinct-height exterior suffixes remain distinct; alternatively
injectivity yields distinct images of all its old distinct subtrees.
Thus this transfer preserves the original rank-one expanded-tree and
ordinary subtree-DAG lower bounds for the finite witness families.

## Consequence for two states

**PROVED.** Suppose an onto two-state observer contains a binary
terminal (f) such that the non-LG minimal-branching theorem of
baseline §7 applies to (f) and some designated leaf value (x).
Then the same lower bound holds over the ambient signature even if
there is no ambient leaf of value (x).
If an ambient leaf of value (x) exists, restrict to (f) and that
leaf. Otherwise all leaves have the other value (y).
Ontoness gives a term of value (x); a minimum-size such term
has an outer symbol (g) whose arguments all have value (y).
Hence (g(y,ldots,y)=x). Because the chosen one-leaf restriction
of (f) at (x) is onto the two states, (f(x,x)=y).
If (f(y,y)=x), the one-leaf restriction at (y) is onto as
well, and (f) is still non-LG on the same two-state algebra;
one can instead use that restriction. If (f(y,y)=y) then
(g
e f), and the inflation theorem applies with (D=g(a,ldots,a))
for any ambient leaf (a). No new terminal is added in either case.
This gives one proof of the ambient reduction for the negated
projections, the implicational cases of baseline §7, and NAND/NOR.
It does not settle AND/OR, bare projection, or arbitrary higher-arity
branching operations that have no suitable binary terminal.
