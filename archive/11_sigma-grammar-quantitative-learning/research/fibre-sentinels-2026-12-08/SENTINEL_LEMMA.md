# Two repeated-seed sentinels

**PROVED.** Let \(L\) be substitutable for a fixed finite word typing, and let \(a\) be a letter of idempotent type \(e\). Work in a reduced binary positive-yield CFG (unit rules allowed), with \(N\) nonterminals and ordinary shortest-yield length at most \(T\ge1\). All factor distributions below are the full two-sided distributions in \(L\), and \(\sim\) is their equality. Fix \(q\ge1\). Call a word *hard* if it starts and ends with \(a\) and contains \(q\) disjoint \(a x a\) factors with \(x\notin a^*\). Assume for every hard word \(\omega\) for which \(\omega a^j\omega\) occurs for some \(j\ge0\):

- its type \(k\) is idempotent (automatically \(ek=ke=k\));
- every occurring word of the form \(\omega u\omega\), with \(u\) arbitrary including empty, has type \(k\).

Then all realized pure yields at each nonterminal have pure, same-type distribution representatives of polynomial length in \(N,T\), for fixed \(q\). This permits different hard words to have different types. The second hypothesis fixes the type only once the two sentinels are chosen.

## 1. Reserve outer copies without losing the bulk of a pure yield

Choose a shortest pure derivation at the given nonterminal, minimizing its nodes subject to length, and choose an accepting derivational occurrence of its root. By minimality each subtree is a shortest pure yield for its own label, and no label repeats on a path. Base seeds are the subtrees of yield length \(>T\) whose children all have lengths \(\le T\); they are disjoint, binary, and have lengths in \([2,2T]\). Every base seed has a nonpure alternative of length at most \(T\). Macro-seeds are minimal subtrees containing \(2q+1\) base seeds. As in the [threshold argument](../fibre-guarded-2026-12-08/THRESHOLD_GUARDS.md), a macro-seed has length at most \(2B\), a macro-seed-free subtree has length at most \(B=(2q)(N+2)T+T\), and a subtree with \(j\ge1\) macro-seeds has length at most \(j(N+2)B\). Consecutive macro-seed starts have distance at most \(2(N+1)B\). These bounds follow from the height bound \(N\): thin side-branches off paths to seeds account for the leftover leaves.

Mark the first and last macro-seed of each label, with a single mark if they coincide. Include the paths from the original root to each marked macro-seed root. Their union has at most \(2N^2\) nodes; the marked macro-seed subtrees themselves have total length at most \(4NB\). What remains is a collection of at most \(2N^2\) off-path subtrees. Every macro-seed label \(Y\) occurring in one of these subtrees has an occurrence of \(Y\) as a macro-seed strictly before it and another strictly after it, both outside that off-path subtree. Indeed its first and last occurrences are marked and cannot lie inside the subtree. If there are no marks, the original yield is already at most \(B\).

It suffices to shorten the pure yield of each off-path subtree up to distribution equivalence. Fix one such subtree with root \(A'\). If it has at most \(2N\) macro-seeds then it is already short. Otherwise follow the longer child to the last subtree \(X_h\) with at least \(2N+1\) macro-seeds, along a path \(X_0=A',\ldots,X_h\). Let \(n_i\) denote the pure yield length at \(X_i\); \(n_i\le2n_{i+1}\), and \(n_h\le4N(N+2)B\) since its longer child has at most \(2N\) macro-seeds. In \(X_h\) choose two macro-seeds with a common label \(Y\) by pigeonhole. Call the earlier one the *inner seed*. It will be the same for every \(X_i\). As all macro-seeds of that label have the same pure yield \(a^b\), \(b\) is well defined.

Construct one fixed short alternative \(\omega\) of \(Y\) in one of its macro-seed occurrences: replace base seeds \(2,4,\ldots,2q\) by their ordinary shortest yields. Inside \(\omega\) these nonpure yields have disjoint pairs of adjoining \(a\)'s, because intervening base seeds each have length at least two. The outermost base seed on each end preserves the first and last \(a\)'s. Thus \(\omega\) is hard and \(|\omega|\le2B\). The same literal yield can replace any macro-seed of this label; replacements at distinct sites are independent. Replacing two at once shows that \(\omega a^j\omega\) occurs for their intervening pure gap \(j\), so the two hypotheses on \(\omega\) apply.

## 2. Commutation gcd and collapse

Let \(d_0\) be the smallest start distance over pairs of macro-seeds of label \(Y\) in the original pure derivation, \(g=d_0-b\ge0\), and let \(d\) be the gcd of all their positive start distances. In particular \(1\le d\le d_0\le n_h\). The minimizing pair for \(d_0\) need not lie in \(X_h\). For each start distance \(D'\), replacing only the first or only the second member of the pair gives factors \(\omega a^{D'}\) and \(a^{D'}\omega\) of type \(k\) in a common accepting context. Thus each such distance commutes with nonempty distribution. Such distances are closed under positive differences: if \(0<p<r\) commute with nonempty distribution, then
\[
 a^p(a^{r-p}\omega)=a^r\omega\sim
 \omega a^r\sim a^p(\omega a^{r-p}).
\]
Strip the prefix \(a^p\) by sharing the resulting context, since the compared suffixes have type \(k\) and occur. Euclid's algorithm now gives \(\omega a^d\sim a^d\omega\). For the minimizing pair at distance \(d_0\), compare replacing both seeds to replacing only the first. It gives \(\omega a^g\omega\sim\omega a^{d_0}\), since both factors have type \(k=k^2\). Put \(z=\omega a^g\), which occurs in that first-only replacement. Then
\[
 za^d\sim a^dz,\qquad zz\sim a^{d_0}z,\qquad
 \omega a^x\omega\sim a^{x-g}\omega a^{d_0}
 \quad(x\ge g,\ x\equiv g\bmod d).
\]
The last relation moves \(x-g\) past \(\omega\), then uses the minimizing-pair comparison. Crucially this treats \(d\) and \(d_0\) separately: a gcd distance is not assumed to be a realizable seed distance.

## 3. Borrow through the sentinels

Replace the two marked outside macro-seeds of label \(Y\) (first and last) by \(\omega\). In the accepting occurrence, let \(P_i,Q_i\) denote the pure gaps from the left sentinel to \(X_i\) and from \(X_i\) to the right sentinel. Let \(L_i,R_i\) be the pure lengths before and after the inner seed within \(X_i\), so \(n_i=L_i+b+R_i\). Take an ordinary shortest yield \(\omega_i\) of \(X_i\), \(|\omega_i|\le T\). Replacing the whole \(X_i\), or just its inner seed, gives in a common outer context the factors
\[
 \omega a^{P_i}\omega_i a^{Q_i}\omega,\qquad
 \omega a^{P_i+L_i}\omega a^{R_i+Q_i}\omega.
\]
Both have type \(k\) by the sentinel hypothesis, hence are equivalent. They may be far longer than polynomial.

For \(P_i\ge g\), replace \(P_i\) by its congruent representative \(P'_i\in[g,g+d-1]\); for \(P_i<g\) keep \(P'_i=P_i\). Define \(Q'_i\) symmetrically. Commute the removed multiples of \(d\) through the two sentinels to the outside, then put them in the shared outer context. The two remaining anchored factors are equivalent because they still occur and have type \(k\). The shortened gaps \(A_i=P'_i+L_i\), \(B_i=R_i+Q'_i\) are both at least \(g\): before clipping they are gaps between pairs of \(Y\)-seeds, and clipping either leaves the gap unchanged or retains at least \(g\) letters. The same reason and \(d\mid d_0\) give \(A_i,B_i\equiv g\pmod d\) (start distances are multiples of \(d\); each gap subtracts \(b\)).

Use the code
\[
 z_i=\omega a^{P'_i}\omega_i a^{Q'_i}\omega a^g.
\]
By the anchored comparison and the two gap collapses,
\[
 z_i\sim a^{E_i}z,\qquad E_i=A_i+B_i-2g+2d_0\in d\mathbb N.
\]
In the second collapse the gap after the first collapse is \(B_i+d_0\), still at least \(g\) with the same residue. The annotated value \(V_i=E_i+d_0\) satisfies
\[
 V_i=n_i+P'_i+Q'_i+b+d_0,\qquad
 n_i\le V_i\le n_i+6d_0,\qquad
 V_i\le8 V_{i+1}.
\]
For the last inequality use \(d_0\le n_h\le n_{i+1}\) and \(n_i\le2n_{i+1}\). These crude constants suffice. Every code has length \(O(N^2B+T)\), and \(V_h\) is polynomial. No short \(\omega_i\) was required to have the type of the inner replacement.

## 4. Counting uses a short context, not the long sentinel context

Use an ordinary short accepting derivational context of \(A'\), of length at most \((N-1)T\) by following a shortest reaching path and filling side branches. In this *different* context, replace the inner seed by \(\omega\). The resulting yield has shape \(a^{L_0}z a^{R_0-g}\) because the second equal-label seed inside \(X_h\) ensures \(R_0\ge g\). Move multiples of \(d\) past \(z\) and put the two remainders in the exterior context. At this fixed context the resulting canonical accepted word is \(a^{V_*-d_0}z\), where \(d\mid V_*\) and \(n_0-2d<V_*\le n_0\), and the new outer context has polynomial length. Although the code comparison was discovered in the old long context, it is equality of **full distributions**, so the new context can be used.

Use [the period and permutation count](../fibre-guarded-2026-12-08/GUARDED_LETTER.md#3-period-and-counting). Its inputs here are: all \(a^f z\) are of one type \(k\); \(z\) occurs, \(z a^d\sim a^d z\), and \(z^2\sim a^{d_0}z\) with \(d\mid d_0\). Therefore an annotated product containing a code is equivalent to \(a^{v-d_0}z\), where \(v\) is its additive value. In the fixed context its membership is \(v\equiv V_*\pmod D\), where \(D\) is the lcm of \(d\) and the positive period of \(a^f z\), or \(D=\infty\) for equality only. (The period argument does not require that \(d_0=d\).) Put \(\Lambda=\min(D,V_*)\).

For clarity the changed constants are as follows. Select superincreasing code values starting at \(V_h\) if below \(\Lambda\), then walking toward the root until the next value exceeds the current sum. If the addition reaches \(\Lambda\) stop; otherwise retain it. Crossings exist because \(V_0\ge n_0\); they are at most eight times the previous sum, so \(\Lambda\le9^M V_h\) after \(M\) selected codes, including the stopping crossing. If \(M\ge6\), fill the positive remainder \(V_*\) minus the selected sum by greedily dividing by \(V_0,\ldots,V_h\) and appending a pure block. It is less than \(V_0\), each later quotient is at most seven, and the final pure length is less than \(V_h\). Thus the filler is polynomial. The unchanged balanced-node splicing count on all permutations bounds \(M=O(\log(N+T+2))\), since code lengths, filler, outer context and number of grammar labels are polynomial. For \(M<6\) the same bound is immediate. Thus \(\Lambda\) is polynomial. If it equals \(V_*\), then \(n_0<V_*+2d\) is polynomial. Otherwise the positive period supplies a short pure representative, as two accepted exponents \(p_0,2p_0\) of \(a^fz\) give \(a\sim a^{1+p_0}\). Shorten each off-path subtree of §1 in this way and concatenate with the unchanged marked macro-seed yields. Congruence preserves the distribution, and purity preserves the type. This proves the lemma.
