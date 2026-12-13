# A4 — smaller exponent in the multihole residue count

Two independent complete improvements (no new promise; arity remains distinct from fan-out).

## A4a: Count actual normal-form images, not all words in the convenient envelope

Theorem 3.3's algorithm keeps one entry per length-c key z, with output block P_z U_z^{i_z} a_z Q_z. The finite key list is ordered by first appearance; each key appears at most once in the list, with integer i_z>=1. P_z, U_z, a_z, Q_z are fixed by the key. The final suffix has length <c. Write K=|Sigma|^c. The number of ordered lists of distinct keys is a constant <=sum_{j=0}^K K!/(K-j)!, and suffix choices are constant. Thus the actual output language is contained in the fixed regular language R_s equal to the finite union, over ordered distinct-key lists and short suffixes, of
 P_{z1} U_{z1}^+ a_{z1}Q_{z1} ... P_{zj} U_{zj}^+ a_{zj}Q_{zj} v.
This is bounded, contains epsilon, and has |R_s intersect Sigma^{<=n}| <= C_s(n+1)^K. Fixed literal pieces do not contribute independent exponent parameters. It is effectively enumerable in time polynomial in n for fixed s, using those ordered lists. The original reduction algorithm is unchanged.

In §4 one may keep the original B_s spelling bound for decomposition and marking, but count the normalized residue words in R_theta with exponent K_theta, not b=3K_theta+1. In §7 and §8 one may use R_s as the bounded envelope (or use R_s only for enumeration and sparse sample counting, retaining B_s elsewhere). Every normal form is in R_s, and no correctness argument requires the larger envelope. R_s is a finite union of bounded expressions with fixed literal factors; for Boolean decision, either retain B_s or express literals via fixed exponent 1. No change to the equivalence or length preservation proof. The number of variable power blocks in the actual normal form is <=K rather than 3K+1; its fixed literal material is <=c(K+1).

## A4b: Charge frontier insertion length by parent rules, not by each child separately

§4, Cutting the tree: for the prefix of a postorder traversal, the maximal whole subtrees are the completed children of the next node and earlier siblings along its ancestor path; for the final prefix the only subtree is eta. For a single parent rule r, the sum of ordinary shortest yields of *all* child occurrences plus its literal count is <=T, because r appears in a successful word of length <=T and all components are nondeleting. Consequently the total length of the inserted shortest tuples at a frontier is <=(H+1)T, not JT. Also each child has positive total yield, so r_G<=T, and the number J of frontier subtrees is <=1+r_G H. Hence the existing residue bound can be replaced by
 P'=(H+1)T+3D(f(1+r_G H)+f)=O_{s,t,f}(HT).
The count of normalized residue tuples is now <=C_theta^f(P'+1)^{f K_theta}. The existing savings injection and marked-subtree bound give
 |W| <= M_mk H T [1+r_G C_theta^f(P'+1)^{f K_theta}].
For fixed s,t,f, H=O(g(m+1)^{2f}), M_mk=O(m), P'=O(g T(m+1)^{2f}). This is a genuine improvement of the degree in the grammar/thickness variables, especially when rank is not fixed. If input is normalized nonadjacent using Lemma 2.3, take its own size/thickness and translate as before.

LaTeX replacement:
\[
 P=(H+1)T+3D(f(1+r_GH)+f),\qquad
 C_{\rm rec}=C_\theta^f(P+1)^{fK_\theta},\quad
 K_\theta=|\Sigma|^{3+|\Sigma||\theta(\Sigma^+)|^2}.
\]
The number of distinct ordered key lists and short suffixes is constant;
each key contributes only its exponent. Hence the normal forms of length
at most \(P\) number at most \(C_\theta(P+1)^{K_\theta}\).
At every postorder frontier, the shortest inserted yields belonging to
one parent rule have total length at most \(T\). There are at most
\(H\) such parents, and at the final frontier just the root yield.
