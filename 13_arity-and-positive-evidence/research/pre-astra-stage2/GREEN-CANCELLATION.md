# A5 — replace the factorization-forest step in Local period by Green cancellation

This gives a complete alternative to the "Choose a minimal attainable idempotent" and "Two halves" portions of Lemma 5.2, and a simpler group argument in A3. It does NOT remove all induction in the general case.

Let S be finite, e=s(A) idempotent. For an aligned interval J in A^R define P(J) as the set of all values x in eSe obtainable by length-nonincreasing changes of disjoint original whole subtrees inside J. This includes e. It is monotone under inclusion of aligned intervals, since e x=x e=x. Use Green J-minimal *classes* of P(J), rather than minimal idempotents E(J). Assume every B-copy subinterval realizes some x in a J-minimal class of P(J), not necessarily the same x. Make sites and group by x, root label and rounding widths just as in Lemma 5.2, with A2's minimal qualifying subtree. The whole rounded site has type x (padding by unchanged copies of A); common shortest site word z may be grafted at every site of the group.

Take r=2|S|+1 sites q_1<...<q_r, install z and shorten the gaps by the cover bound. Write sigma_i=s(z followed by gap i). For every a<b put
 q_{a,b}=sigma_a ... sigma_{b-1} x,
 and p_1=x, p_j=q_{1,j} for j>1.
Each q_{a,b} is the type of an independently modified aligned interval in J, and begins and ends with x in the semigroup product. Thus q_{a,b} is in eSe and P(J), with q_{a,b} <=_J x. By J-minimality, q_{a,b} J x, and by finite stability q_{a,b} R x and q_{a,b} L x. In particular all p_j belong to H_x.

Pigeonhole gives a<b<c with p_a=p_b=p_c. We show q_{a,b}=x. If a=1 this is immediate. Otherwise write u=sigma_1...sigma_{a-1}. Then u x=u q_{a,b}. Since u x L x, there is v in S^sharp with v u x=x. Since q_{a,b} R x, write q_{a,b}=x w with w in S^sharp, so v u q_{a,b}=v u x w=x w=q_{a,b}. Applying v to the equality gives x=q_{a,b}. The same argument for b,c yields q_{b,c}=x. The two short halves now have type x, and A^d z has type x because e x=x. All the remaining triple counting, crossing and exponent argument is exactly the existing one. No factorization forest, idempotent f, or idempotent order calculation is needed in this step. Constants improve from r exponential in |S| to r linear in |S|.

Induction: let d(J) be the maximum number of distinct J-classes in a strictly ordered chain of classes meeting P(J). If a subinterval J' avoids all J-minimal classes meeting P(J), then d(J')<d(J): extend any longest chain of classes meeting P(J') down to a minimal class meeting P(J). Use B greater than the polynomial length bound for d(J')<d(J), or B=1 at depth one (P(J) nonempty, monotone). Thus every B-window realizes a J-minimal class of P(J), and the same claim applies. At most the number of J-classes of S polynomial steps. This is still recursive descent, but on Green depth, and the induction and two-halves proof become simpler.

In A3 there is NO need to form P(J), because all site types x and all q_{a,b} belong to the minimal ideal K, so they are automatically J-equivalent; the same cancellation proves two halves. In the Rees matrix K, this is just cancellation in its group coordinate, with the row and column fixed. It also works in noncommutative groups; no commutativity or arbitrary rearrangement of factors is invoked. In a group the three equal prefix products are the elementary ordered analogue of zero-sum subsequences, not Davenport's unordered subsequence theorem.

Source: Kufleitner 2008, Lemma 1 (MFCS p.444) states prefix stability a=xy, a J x => a R x and the symmetric suffix statement. Original in source 14 p.3 and source 13. For the cancellation only the definitions of R and L are used above.

LaTeX fragment (for either general or diagonal case once q_{a,b} H x is justified):
\[
 q_{ab}=\sigma_a\cdots\sigma_{b-1}x,\qquad
 p_1=x,\quad p_j=q_{1j}\ (j>1).
\]
Every \(q_{ab}\) is \(\mathcal H\)-equivalent to \(x\), by stability.
Among \(2|\mathsf S|+1\) values \(p_j\) choose \(p_a=p_b=p_c\)
with \(a<b<c\). If \(a>1\), put \(u=\sigma_1\cdots\sigma_{a-1}\).
The equality \(ux=uq_{ab}\) and \(ux\,\mathcal L\,x\) give
\(vux=x\) for some \(v\in\mathsf S^\sharp\). Since \(q_{ab}=xw\)
for some \(w\in\mathsf S^\sharp\), we have
\(vuq_{ab}=vuxw=q_{ab}\). Thus \(q_{ab}=x\); for \(a=1\)
this is immediate. Likewise \(q_{bc}=x\).
The two halves have type \(x\), as required.
