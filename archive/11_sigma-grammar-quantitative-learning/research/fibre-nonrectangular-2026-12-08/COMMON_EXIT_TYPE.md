# Common short-exit type: no restriction on pure branching

**PROVED.** Let \(L\) be \(s\)-substitutable for a fixed finite monoid typing and \(s(a)=1\). Use a reduced positive-yield binary grammar (unit rules allowed) with \(N\) labels, ordinary thickness at most \(T\ge1\), and one live label \(A\) with a pure yield. In a shortest pure parse of \(A\), suppose that every label whose shortest pure length is \(>T\) has a positive yield of length at most \(T\) of the **same** type \(t\), where \(t\) belongs to a subgroup of the monoid. No condition is imposed on the parse's branching or on products between the other types in \(L\). Then the pure yield has a polynomially short pure distribution representative (in \(N+T\), with degree depending only on the typing). If this holds at each original unit operand in \(K^1\), then all types have polynomial length representatives and hence the standard learner has polynomial evidence; the earlier arbitrary-minimum finishing applies.

This condition allows every reset pair in the entire target, and applies to non-idempotent \(t\). It is a different sufficient route from the bounded-lag hypothesis: here pure parse shapes can be arbitrary, but the short exits must agree in one type. It does not establish that every reduced grammar admits such short exits.

## 1. Obtain a collapse with a count congruence

Let \(q\) be the order of \(t\) in its maximal subgroup, so \(t^{q+1}=t\). Choose a shortest pure derivation of length \(n\) at \(A\), and minimize nodes among ties. Pick any accepting occurrence of \(A\). A heavy node has yield length \(>T\), and a seed is a heavy node with no heavy child. As in the earlier guarded proof, the height is at most \(N\); each seed length is at most \(2T\); a subtree with \(j\ge1\) seeds has length \(\le j(N+2)T\); consecutive seed starts differ by \(O(NT)\). These follow by counting the paths to disjoint seeds and the light siblings. Thus the case with at most \(qN\) seeds is already polynomial. Otherwise follow the heavier child to the last subtree \(X_h\) containing at least \(qN+1\) seeds, staying on \(X_0=A,\ldots,X_h\). Its length is polynomial: its heavier child has at most \(qN\) seeds. Within its first \(qN+1\) seeds, choose \(q+1\) occurrences of the same label \(Y\). Let their common pure length be \(b\), and let \(\omega\) be a short type-\(t\) yield of \(Y\).

Over all pairs of these \(Y\)-labelled seeds in the original pure parse (including pairs outside \(X_h\)), let \(d_0>0\) be the least start distance, \(g=d_0-b\ge0\), and \(d\) the gcd of the start distances. Then \(d\le d_0\le n_h\), where \(n_i\) is the pure yield length at \(X_i\). Replacing just one of the pair or the other gives \(\omega a^D\sim a^D\omega\) at each actual distance \(D\) by sharing a context and type. The nonempty-difference argument of the [sentinel lemma](../fibre-sentinels-2026-12-08/SENTINEL_LEMMA.md#2-commutation-gcd-and-collapse) gives \(\omega a^d\sim a^d\omega\); it needs only that \(a\) have identity type.

In the selected cluster, let \(G_1,\ldots,G_q\) be the gaps between these \(q+1\) seeds. All satisfy \(G_i\ge g\) and \(G_i\equiv g\pmod d\). Replace all selected seeds or just the first. The central factors (from start of first seed to end of last) are
\[
 \omega a^{G_1}\omega\cdots a^{G_q}\omega,\qquad
 \omega a^{qb+\sum_iG_i}.
\]
They have a common accepting context and both have type \(t\), by \(t^{q+1}=t\). Move the excess powers \(a^{G_i-g}\) to the outside of the comparison by commutation and put their common prefix in the context; the stripped factors still have the same type \(t\). Then append \(a^g\) by congruence and write \(z=\omega a^g\). This yields
\[
 za^d\sim a^dz,\qquad z^{q+1}\sim a^{qd_0}z .
\]
The word \(z\) occurs in the first-only replacement, which retains at least \(g\) pure letters after \(\omega\). In particular a product with a positive number of codes congruent to \(1\bmod q\) can canonically reduce to a single \(z\).

## 2. Form short codes on the heavy chain

The first chosen seed is contained in all \(X_i\); write \(n_i=L_i+b+R_i\) for its left and right pure lengths inside \(X_i\). Since the second chosen seed also lies there, \(R_i\ge d_0\ge g\). A short exit \(\omega_i\) of \(X_i\) of type \(t\) shares a context with the yield \(a^{L_i}\omega a^{R_i}\) at that label, so they are equivalent. With added pure padding \(u_i,v_i\in[0,d-1]\), arrange \(L_i+u_i\equiv0\), \(R_i+v_i\equiv g\pmod d\). Then
\[
 z_i=a^{u_i}\omega_i a^{v_i}\sim a^{E_i}z,\qquad
 V_i=E_i+d_0=n_i+u_i+v_i ,
\]
where \(E_i=L_i+u_i+R_i+v_i-g\) is a nonnegative multiple of \(d\). The code lengths and \(V_h\) are polynomial. Also \(V_i\le 2 V_{i+1}+2d\le4V_{i+1}\) since \(n_{i+1}\ge n_h\ge d\). Assign value \(V_i\) to a code and value \(f\) to any pure block \(a^f\) with \(d\mid f\). By the two laws of §1, every product of value \(V\) with positive code count \(1\bmod q\) is equivalent to \(a^{V-d_0}z\). Indeed commuting gives all powers and copies of \(z\) grouped, and each \(q+1\) collapse reduces the number of \(z\)'s by \(q\), compensating by exactly \(qd_0\).

In a short original reaching context of \(A\), replace only the first chosen seed and align remainders modulo \(d\) as in the sentinel proof. This gives an accepting fixed context for \(a^{V_*-d_0}z\), with \(d\mid V_*\), \(n-2d<V_*\le n\) and polynomial outer length. Let \(P\) be the least positive pure period or infinity, as in [the bounded-lag proof](BOUNDED_LAG_FRONTIERS.md#1-period-of-the-pure-letter). If two canonical values whose difference lies strictly between \(0\) and \(P\) both gave acceptance here, §1 of that proof would give a smaller positive period, contradiction.

## 3. Reserve filler value to obtain the right code count

Set \(\Lambda=\min(V_*,P)\). When \(\Lambda\le 2(q+1)V_h\), \(\Lambda\) is already polynomial. Otherwise select superincreasing values starting at \(V_h\) and walking toward the root, taking the first larger than the current sum only if adding it stays below \(\Lambda/2\). The crossing is at most four times the previous sum, and a crossing exists while needed since \(V_0\ge V_*\). Thus the final selected sum \(W<\Lambda/2\) and \(\Lambda\le 2\cdot5^M V_h\), with \(M\) selected codes. In particular \(V_*-W>qV_h\).

Reserve \(qV_h\) in the filler. Greedily fill \(V_*-W-qV_h\) by the values \(V_0,\ldots,V_h\) in order, leaving a positive or zero remainder \(r<V_h\). The first quotient is zero and later quotients are at most three. Append \(k\in\{0,\ldots,q-1\}\) copies of \(z_h\) to make the total code count, **including the selected codes**, equal to \(1\bmod q\); the final pure filler has length \(r+(q-k)V_h\). All terms are multiples of \(d\); the filler has the exact intended total value and polynomial literal length. This reserved pure material is the count correction. Greedy filling without the reserve could have the wrong group residue.

Now all permutations of the selected codes with the fixed filler in the same context are accepted. In the balanced-subtree splice include the count of complete selected codes in the record exactly as in [the bounded-lag splicing proof](BOUNDED_LAG_FRONTIERS.md#4-splice-at-a-count-preserving-cut). The total code count remains unchanged so the collapse remains valid. Different inside sets have distinct sums with absolute difference \(<P\), incompatible with acceptance. The unchanged factorial bound forces \(M=O(\log(N+T+2))\). It gives polynomial \(\Lambda\). When \(\Lambda=V_*\), the pure yield is itself short; otherwise the pure period gives a short pure equivalent. This proves the claim.
