# Two-sided wrapped duplication without an extreme phase return

**PROVED.** Fix \(r\ge2\), \(\lambda,\rho\ge0\) and \(c=\lambda+\rho>0\). Let \(s(a)=1\) in a fixed finite monoid typing. In a live display of an \(s\)-substitutable context-free target suppose that
\[
 A_0\to a,\qquad A_i\to a^\lambda A_{i-1}^{\,r}a^\rho
\]
are distinguished pure rules, and every \(A_i\) has a nonempty short exit of length \(\le T'\) with arbitrary raw type. Then the pure yield from each \(A_H\) has a polynomially short pure distribution representative. This includes the formerly uncovered fixed phase example \(A\mapsto BAAB,\ B\mapsto B,\ B_0\to a\), with both ends leaving the branching phase. Fixed literal \(a\)'s can equivalently be unary phase operands whose displayed yields are these same literal powers. Grammar size and ordinary thickness refer to a reduced binary grammar for the same \(L\).

## 1. A bounded commutation modulus comes from across the wrapper

Let \(n_0=1,\ n_i=rn_{i-1}+c\). For any level \(j\le H-2\) with short exit \(\mu\), two adjacent copies of \(A_j\) in \(A_{j+1}\) give the witnessed commutation \(\mu a^{n_j}\sim a^{n_j}\mu\). Next take the last \(A_j\) of one \(A_{j+1}\) child and the first \(A_j\) of the next \(A_{j+1}\) child in \(A_{j+2}\). Their starts are separated by \(n_j+\rho+\lambda=n_j+c\), giving the second witnessed commutation. Both arguments compare substituting at just one identical-label site or the other; the raw type does not change when \(a\)'s move across the exit. By the positive-difference cancellation of [the phase proof](PHASE_RETURNS.md#3-compare-the-code-values-and-force-a-small-period-or-a-small-yield), the same exit commutes with \(a^d\) for \(d=\gcd(n_j,c)\le c\).

Let \(P_a\) be the least pure positive period or infinity. As before restrict to levels \(\le m<H\), with \(m\) the last satisfying \(2n_m\le P_a\), or \(H-1\) for no period. Pigeonhole short exits by raw type and **level residue modulo \(c\)**, reserve the lowest level \(j\) of the class as a scout, and retain \(M\) other levels. Small classes force bounded \(m\); for large classes the scout is at least two levels below the top, so both distances used above are available. All counted levels \(i\) have \(i-j\) divisible by \(c\). In the pure \(A_i\) derivation its first \(A_j\) starts after \((i-j)\lambda\) units, a multiple of \(d\); also \(n_i-n_j\) is divisible by \(d\) by the recurrence. Thus comparing the whole short exit \(c_i\) with just the scout replacement gives
\[
 c_i\sim a^{(i-j)\lambda}\mu a^{n_i-n_j-(i-j)\lambda}
     \sim a^{n_i-n_j}\mu .
\]
Let \(\eta\) denote the short exit of the smallest counted level \(i_*\). It inherits commutation with \(a^d\). Comparing other counted exits with the first \(A_{i_*}\) gives \(c_i\sim a^{n_i-n_{i_*}}\eta\), with all offset powers multiples of \(d\).

## 2. Packing now leaves short fixed gaps, not long unknown gaps

Use the selected level sites in decreasing order. Descend through the first \(A\)-child to the largest selected site; at each descent there are only \(\lambda\) literal unit letters before the child. After using a site at level \(i\), the next available operand is a second \(A_i\) child, since \(r\ge2\). Descend through this next operand to the desired lower level. In contrast to the earlier contiguous-prefix lemma, here there are fixed pure gaps between the short code slots. Their entire length is \(O(H\lambda)\), because the total number of descending steps is at most \(H\). After the last selection the suffix consists of \(O(rH)\) nonterminal pieces, with polynomial-size short exits, and \(O(H\rho)\) literal wrappers. The original exterior reaching context also has polynomial size.

Keep the slot-by-slot gap lengths \(g_1,\ldots,g_{M-1}\) fixed. For any sequence of \(M\) counted codes the product with these gaps has canonical form
\[
 a^{V-Mn_{i_*}}\, Z,\qquad
 Z=\eta a^{g_1}\eta\cdots a^{g_{M-1}}\eta ,
\]
where \(V\) is the sum of the \(n_i\)'s of those codes. All movable offset powers commute with each other, with the fixed pure gaps and with \(\eta\). The literal gaps themselves need not have lengths divisible by \(d\). It follows that every permutation of the selected codes with the fixed gaps is accepted in one short context.

## 3. Splice with a slot-aware record

Use the balanced grammar interval as in [the earlier interchange argument](../fibre-nonrectangular-2026-12-08/BOUNDED_LAG_FRONTIERS.md#4-splice-at-a-count-preserving-cut). In addition to the nonterminal and absolute endpoints, record for each endpoint its abstract code-slot or fixed gap index, the offset, and the code identity if inside a code. Also preserve the complete-code count. When records agree, splicing rejoins cut codes, keeps the exact same fixed gap sequence and keeps the number of slots. Fixed exterior material is treated as a first or last nonvariable piece. Coincident boundaries of empty gaps can use a fixed convention. All offsets are bounded by the polynomial length of the observed sentences.

The new canonical base \(Z\) is unchanged, so unequal subset sums of counted \(n_i\)'s would force a smaller pure period. The weights are superincreasing and their sum is \(<2n_m\le P_a\) when the period is finite. The number of records is polynomial, and each fixes a balanced subset of indices with at most \(j!(M-j+1)!\) permutations when \(j\) whole codes lie inside. Thus \(M=O(\log Q)\) and \(m=O_{c,s}(\log Q)\) for polynomial input parameter \(Q\). If \(m=H-1\), the actual \(n_H\) is polynomial; otherwise \(P_a<2n_{m+1}\) is polynomial. This proves the bound.

The method needs bounded, repeatable wrapper lengths to obtain its small gcd and to keep gaps short. It does not establish that arbitrary mixed routing, or a reducible system with uncontrolled downstream growth between recurring operands, always admits such a slot layout.
