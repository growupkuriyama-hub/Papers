# A fresh-padding transfer for a higher-arity minor

**PROVED (restricted).** Suppose a finite simple-tree witness
language \(L\) on a signature with a binary terminal \(f\)
is canonically substitutable in sorts zero and one. Replace
each \(f\)-node by an \(r\)-ary \(F\)-node, keeping its two original
children in two different predetermined slots, and putting a
fixed leaf in each other slot. The padding leaves may vary by
slot, but none may occur as a leaf of the original witness, and
\(F\) cannot already occur in the source. No other symbol changes.
Interpret \(f\) by the binary minor of \(F\) given by those padding
values, on the same state carrier. Then the padded language is
canonically substitutable at the same two sorts over the ambient
signature. It preserves the grammar's operand arity, parameter
bound, evidence lower bound from a fibre, and, for a forced
tree, the number of distinct old subtrees as a lower bound on
the number of distinct padded subtrees.

**Proof.** Decoding deletes the unused children at each \(F\);
it is inverse to inflation on exterior subtrees and injective.
The path in an outside context determines whether the cut
lies at one of the added leaves (interior), or is exterior:
at \(F\) an inactive slot always ends at its padding leaf.
For a shared ground application, interior cuts have a
prescribed literal plug; exterior applications correspond
exactly to source applications. The values of exterior
objects and pure exterior factors are unchanged by inflation.

For sort one, a shared environment \((K,t)\) fixes the role of
the first cut by \(K\). An interior first cut admits only the
identity factor. From exterior first cuts a nonidentity
factor is either pure (its path stays exterior), or has a
last step at \(F\) into a fixed inactive slot. In the second
case the factor is usable only with the single padding leaf
of that slot, because hole directions and terminal labels
are part of the factor. In the pure case, all applications
begin and end exterior and correspond exactly to old ones.
The two cases cannot share a plug because no old exterior
subtree inflates to a padding leaf. Two impure factors of
the same type sharing a plug have identical singleton plug
sets. Their completions at the plug share an outside context,
have equal types, and have equal ground distributions by
sort zero. Thus their entire sort-one distributions agree.
The identity factor is identical to itself at any interior
use. If at an exterior use it shares an application with a
distinct pure equal-typed factor, the source substitutability
would make their distributions equal. A positive factor in
the identity distribution can be inserted repeatedly at the
same outer prefix, since acceptance of \(K[t]\) implies
acceptance of \(K[Z[t]]\) for every such plug; this makes the
finite source language infinite. Hence that case cannot occur.
An impure factor cannot share an exterior identity use
because the respective plugs are interior and exterior.
This completes the cut proof.

The linear map on templates changes each rule cost by at most
a fixed factor, preserves all operand occurrences, multiplies
ordinary witness sizes by at most that factor and commutes
with observer evaluation. If all members of an excluded
fibre are large, the corresponding padded fibre has the
same property: exterior subtrees are images of the distinct
old subtrees. Apply the baseline output-fibre exclusion lemma
to the padded target and its filter. This is a statement
about tree syntax, not about adjoining names for operations.

**Boundary.** Freshness is essential to the proof: if an
inactive-slot leaf also occurs literally in the old body,
a pure exterior factor and an impure factor may share its
plug. Their plug sets cannot be identified by the above
argument. Nonleaf padding additionally introduces cuts
within the padding trees. Neither is covered. In
particular the stated theorem does not handle all fixed
alphabets with just one or two leaf symbols.

**REFUTED (drop freshness).** A short exact failure already occurs
with \(f=\mathrm{XOR}\), leaves \(a=0,b=1\), and
\(L=\{a,f(b,b)\}\). Its two value-zero subtrees are both used
only at the root. Its sole value-one ground operand is \(b\).
For rank one, the two positive factors \(f(\Box,b),f(b,\Box)\)
have the same singleton application \((\Box,b)\) and the same map
(negation); the identity has a different map. These are all cuts.
Thus \(L\) is canonically substitutable. Pad by the *existing*
leaf \(a\) in the third slot of \(F(x,y,z)=x\oplus y\).
The distinct value-zero trees \(a,F(b,b,a)\) share the empty
context, but \(F(b,b,\Box)\) accepts only the former. The
padded target fails even at sort zero. This does not refute
a different coding or T2.
