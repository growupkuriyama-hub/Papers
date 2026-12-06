# D1: standalone noncommutative block replacement (CHECKED-LOCAL)

The older 02-v4 appendix at blob 079d3cf6d30e74409992fd38ba69583361e59295 has a sharper order-homogenization bound. The proof here uses finite Ramsey (weaker constants) and will let this manuscript supply its own existence proof. The older contribution must remain credited. In the Rees-window application there are at most f output rows, and owners have at most f clusters; this matches the group lemma, including nested/close occurrences handled by cluster conflict. Width-one and abelian estimates remain unchanged.

```latex
\begin{lemma}[Simultaneous ordered block replacement]\label{lem:standalone-block}
Fix a finite group $H$ and $f\ge1$. Consider at most $f$ ordered
rows of group factors with constants, where each owner occurs in
at most $f$ positions, each replaceable by a specified alternative.
There is a constant $M_{H,f}$ such that, for at least $M_{H,f}$
owners, switching the positions of some nonempty set of owners
preserves every row product.
\end{lemma}
\begin{proof}
An owner with no occurrence can be switched alone. Otherwise
restrict to owners with the same list of numbers of positions
per row, labelling their positions by the row and their order
within that row. There are only finitely many lists. Index the
owners arbitrarily. Colour a pair $i<j$ by all comparisons
between a labelled position of $i$ and one of $j$ on the same
row, including comparisons of equally labelled positions.
The number of colours depends only on $f$. By finite Ramsey,
if the original population is large enough, there are
$n=\max(3,|H|^f)$ owners with homogeneous comparisons.
Freeze all other factors and absorb them into constants.

Here is the resulting order structure on a row. Each position
label is monotone in the owner index. Two labels of the same
direction either lie in separate intervals or interleave by
index, so each index precedes the next one for both labels in
the increasing case (and the reverse for decreasing).
To see this for two increasing labels $t,u$, the predicates
$t_i<u_j$ and $u_i<t_j$ are constant for $i<j$.
If both hold, the labels interleave. If neither holds,
$t_1<t_2<u_1<u_2<t_1$, impossible. If just one holds,
one label is entirely to the left, including at equal indices:
for instance $t_i<u_j$ and $t_j<u_i$ for $i<j$ force
$t_i<u_i$ by monotonicity of $t$, using a larger index
when available, and of $u$ at the last index.
Reverse the owner order for two decreasing labels.
If $t$ increases and $u$ decreases and both predicates hold,
then $t_2<u_3<u_1<t_2$; if neither holds, then
$t_2<t_3<u_2<t_1<t_2$. Thus opposite
directions can only be separated. In the case $t_i<u_j$
and $t_j<u_i$, equal indices are ordered as well:
an inequality with a later $t_j$ handles every index except the
last, where $t_n<u_{n-1}$ alone is insufficient but the fixed
within-owner order rules out a reversed last comparison.
Indeed a reversed within-owner order everywhere would
contradict the two off-diagonal comparisons together with
$t_2<t_3$ and $u_2>u_3$; one can use
$t_2<u_3<u_2<t_2$. The other mixed case is symmetric.

Interleaving is transitive: if $t,u$ and $u,v$ interleave,
they have the same direction, and, taking it increasing,
separation $t<v$ gives $v_1<u_2<t_3<v_1$; the opposite
separation gives the symmetric contradiction. Hence groups of
interleaving labels occupy disjoint contiguous regions.
Each region is a sequence of owner chunks in increasing or
decreasing order, with the same within-chunk order.

In each region absorb fixed factors between positions into
the adjacent chunks (the same assignment for each choice).
Let $P_j,Q_j$ be the original and all-switched prefix products
through chunk $j$ in physical order. Switching an interval
of chunks $(a,b]$ preserves the region product exactly when
$P_aQ_a^{-1}=P_bQ_b^{-1}$: the new product is
$P_a Q_a^{-1} Q_b P_b^{-1} P_n$.
For each cut of the owner order, store these group elements
over every region, using the reversed cut $n-j$ for decreasing
regions. There are at most $f$ regions across all rows (each
contains a position label), hence at most $|H|^f$ states.
Two equal states give a nonempty interval in owner order
that preserves every region, hence every row.
\end{proof}


```
