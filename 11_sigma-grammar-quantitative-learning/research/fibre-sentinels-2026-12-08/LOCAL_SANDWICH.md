# Nonrectangular minimum: a language-local upper bound

**PROVED (conditional upper, not a classification).** Let \(S=K^1\) for a finite completely simple semigroup \(K=M(G;I,\Lambda;P)\), with a fresh unit. Fix an onto typing with exactly one unit letter \(a\). Each other letter \(b\) has reset type \((i_b,g_b,\lambda_b)\) in \(K\). For a typed-substitutable context-free target \(L\), let \(E_L\) record the ordered pairs \(b,c\) that occur consecutively among reset letters in a target word, allowing arbitrary \(a\)'s between them. Assume the **used** sandwich entries factor: there exist \(U_b,V_b\in G\) such that
\[
 P_{\lambda_b i_c}=V_b U_c\qquad ((b,c)\in E_L).
\]
Then the standard learner and reconstruction have polynomial expanded evidence for \(L\), measured in its display grammar size and ordinary thickness. The bound can be taken uniform over all targets with this condition at the same fixed typing. This can hold for a nonrectangular Rees matrix \(P\); it makes no claim about targets in which the displayed equations have no solution.

## Proof

For a raw word \(w\) with reset sequence \(b_1,\ldots,b_t\), \(t\ge1\), the group coordinate of its \(K\)-type is
\[
 U_{b_1}^{-1}\psi(w)V_{b_t}^{-1},
 \qquad \psi(a)=1,\qquad \psi(b)=U_b g_b V_b,
\]
whenever \(w\) occurs in a target word. This follows by multiplying along the allowed consecutive reset pairs. Its row and column are those of the first and last resets. The map \(\psi:\Sigma^+\to G\) is a group-valued word morphism, **not necessarily** a function of the raw \(S\)-type. Use it to decorate the letters by their running group states in fixed-endpoint slices (no blocking is needed for the fresh unit). These slices remain substitutable for the raw \(S\)-type: if same-type factors share a decorated context, they already agree on the two group endpoints, hence on \(\psi\). At any other occurrence of one literal decorated factor its entry state is the same, so gluing the other preserves both state boundaries; raw membership is preserved by typed substitutability in \(L\). The fixed-group product grammar has polynomial ordinary thickness by the same marked-profile proof as before.

For a decorated unit token \(A=(g,a)\), use \(q=1\) in the sentinel lemma. An occurring hard word \(\omega\) begins and ends with \(A\), hence \(\psi(\omega)=1\), and it contains at least one reset. Let \(b,c\) be its first and last reset letters. Every occurring \(\omega u\omega\) starts and ends in group state \(g\), with first and last resets still \(b,c\); thus its raw type equals that of \(\omega\). If \(\omega a^j\omega\) (with the periodic token used for the \(a\)'s) occurs, then the pair \((c,b)\) belongs to \(E_L\), so \(P_{\lambda_c i_b}=V_cU_b\). The displayed group coordinate of \(\omega\) is consequently \(U_b^{-1}V_c^{-1}=P_{\lambda_c i_b}^{-1}\), exactly the idempotent coordinate of its \(\mathcal H\)-class. This verifies the lemma's two hypotheses; the lemma only uses such repeatable hard words. It gives short unit-type representatives in the encoded grammar, hence in \(L\) by decoding into the original occurrence and then typed substitutability. Finish bottom types by the arbitrary-minimum argument of the previous round and take the typed-thickness witness bound. The choices of \(E_L,U,V\) lie in finite sets at fixed typing, so the polynomial can be chosen uniformly.

The same proof works with a cyclic unit group (one unit letter generates it) and nonunit ideal \(K\). First block at the order of the unit letter, so the only unit block is the pure identity block; all other blocks are reset letters. Require the displayed factorability for the consecutive reset **block** pairs used in each aligned literal-end slice. Choose the group map separately per slice, apply the proof, and restore the bounded suffix of the original operand via the previous suffix-split construction. This is again conditional, not an upper for all such monoids.

## First benchmark not covered unconditionally

Take \(G=C_2=\{1,\gamma\}\) and \(P=\begin{pmatrix}1&1\\1&\gamma\end{pmatrix}\), and adjoin a fresh unit. The literal alphabet \(a,b,c\) can map to the unit, \((1,1,1)\), and \((2,1,2)\), respectively. This generates the whole nine-element monoid: \(c^2=(2,\gamma,2)\), and products with \(b\) supply all other rows and columns at both group coordinates. F holds. For targets avoiding two consecutive \(c\)'s in their reset projection, all used entries are one, so the theorem applies. If all four pairs occur, the three equations with entry \(1\) force \(V_c U_c=1\) too, contradicting \(P_{22}=\gamma\). This is a genuine obstruction to the cochain used in the proof, not an evidence lower bound.

## Attempt that did not close the benchmark

In general one may try \(m=|G|!\) short replacements of equal-label occurrences simultaneously between repeated idempotent anchors \(k\), so the local group contribution \(h=k s(\omega_i) k\) is raised to the identity. This can align the type of the **whole** comparison without a group decoration. However it leaves up to \(2m-2\) internal pure gaps, between variable replacements and nearby sentinels. The proven commuting identities move a multiple of the period past a fixed sentinel, but not past an arbitrary short substitute \(\omega_i\). Only the two exterior gaps can be moved into the context. Thus the construction does not yet give polynomial-length borrow codes; ignoring those internal gaps breaks the permutation-count estimate. Preserve this as an unresolved route, not a lower bound.
