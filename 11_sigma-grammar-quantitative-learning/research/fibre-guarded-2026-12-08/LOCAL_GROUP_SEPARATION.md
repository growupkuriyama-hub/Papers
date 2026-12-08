# Nongroup minimum: bottom finishing and a broader sufficient hypothesis

**PROVED.** Let \(S\) be finite with minimal ideal \(K\). If outside-type distribution representatives have polynomial length, then so do **all** representatives, with no group-minimum assumption. As a consequence the full F classification holds whenever there is a homomorphism \(\phi:S\to H\) to a finite group that is injective on every \(eKe\) with \(e\) an idempotent outside \(K\). The proof includes nongroup minimal ideals. The displayed hypothesis is sufficient here, not asserted necessary for F.

## 1. Finishing in an arbitrary minimal ideal

Use the standard Rees representation \(K=I\times G\times\Lambda\) of a finite minimal completely simple ideal, including the one-element zero case. Its product is
\[
(i,g,\lambda)(j,h,\mu)=(i,gP_{\lambda j}h,\mu),
\]
with all sandwich entries in \(G\). The representation follows from the ordinary finite Rees theorem; no coordinates are assumed for elements outside \(K\).

Add short outside-type representatives as local literal alternatives in the original grammar. As before, derivable types and the language are unchanged. In a shortest \(K\)-typed yield (then minimizing nodes), long subtrees all have type in \(K\) and height is linear in the number of labels. Suppose an ordered antichain has \(2|G|+1\) long nodes. Keep the odd-numbered nodes as anchors \(k_0,\ldots,k_m\), \(m=|G|\). Each gap \(W_i\) (between \(k_{i-1}\) and \(k_i\)) contains one mutable even node and fixed surrounding material. The prefix before \(k_0\) and suffix after \(k_m\) remain fixed.

For a current product \(Y\in K\) through anchor \(k_{i-1}\), its column is the column \(\lambda\) of that anchor. Indeed if the preceding product is in \(K\), use the Rees product; for any external prefix \(x\), \(xk\) still has the column of \(k\) because \(xk=(xk)f\) for a right identity \(f\in K\) of \(k\) in that column. Choose a fixed idempotent \(f_\lambda=(j,P_{\lambda j}^{-1},\lambda)\), which is a right identity of *every* element with column \(\lambda\). Then
\[
 YW_i k_i=Y(f_\lambda W_i k_i).
\]
The left factor of the bracket begins with \(f_\lambda\in K\), and the bracket ends in the next fixed anchor, so its row is \(j\) and its column is the column of \(k_i\). Row preservation follows by the dual left-identity argument. Consequently this gap only right-multiplies the group coordinate of \(Y\) by a group contribution depending on the chosen \(W_i\), not on prior replacement choices. The row stays fixed and the outgoing column is fixed by the anchor.

For each gap compare its old contribution with that after replacing its mutable node by an ordinary shortest yield. Among the \(m+1\) pairs of cumulative group products two identical replacement/original ratios occur, so replacing a nonempty consecutive interval of gaps leaves the cumulative group product, row and column unchanged. The unaffected prefix and suffix therefore give the same \(K\)-type and all selected nodes shorten, contradiction. Thus long nodes have bounded width, yielding polynomial length, and an augmented yield shares the original accepting derivational context with the original type at that label. This reduces the entire nongroup problem to the outside types.

## 2. Injective local group coding suffices

For every idempotent \(e\in K\), \(eSe=eKe\) is a group (multiply through \(K\) first); for \(e\notin K\), \(eKe\) is a proper ideal of \(eSe\) not containing \(e\). Thus condition F is exactly that the positive fibres of idempotents outside \(K\) are commutative. The no-comparable-idempotents argument of the group-minimum proof uses only F. Hence \(I_e/(eKe)\) is nilpotent for the nonunit ideal \(I_e\) of \(eSe\), by the same finite nil argument. In constructing the decorated slice use \(\phi\) instead of \(\pi\). Any guarded hard factor for block \(B_e\) lies in \(eKe\) (not just in \(K\)) by its starting/ending \(e\) and the protected nonunit products. Its group coordinate is the identity because its first and last tokens are the same periodic token on a valid path. By injectivity on \(eKe\), every such factor has the same raw type. All blocking, thickness and factorization-forest arguments apply unchanged with this group tracker. Finish the bottom with §1. The lower bound is unchanged. Multiple group maps, one per outside idempotent, can be combined by taking their finite direct product.

For example, let \(R\) be a \(2\times2\) rectangular band and let \(M=\{1,x,x^2,0\}\), \(x^3=0\), with \(0\) absorbing. For a fixed \(r\in R\), the subsemigroup
\[
(\{0\}\times R)\ \cup\ (\{1,x,x^2\}\times\{r\})
\]
of \(M\times R\) has nongroup minimum, only one outside idempotent and a singleton \(eKe\). It satisfies the hypothesis with the trivial group. An alphabet with one unit-in-the-upper-layer letter, one letter for \((x,r)\), and letters naming the bottom layer satisfies F, including a nontrivial guarded-defect threshold.

**Remaining obstruction.** In \(R^1\) with \(R\) a nontrivial rectangular band and one literal unit letter, F holds, but \(eKe=R\) for the external unit \(e\). It cannot inject into a group. The hard-factor type constancy has an actual failure: \(a b^m a\) and \(a c^m a\) are guarded around blocks of differently placed band values. More generally, for any prescribed threshold \(q\), take \(q\) disjoint \(a b a\) factors versus \(q\) disjoint \(a c a\) factors (when \(b,c\) name distinct band elements); the two hard products differ. This refutes this **unrefined guard** argument in \(R^1\), not the polynomial side of F. The precise open problem is short outside-type representatives in such a minimum, not the bottom types.

## 3. Exact algebraic meaning of the sufficient hypothesis

Suppose there is at least one idempotent outside \(K\). The hypothesis in §2 is equivalent to the following two structural conditions:

1. \(K\) is a **rectangular group**: its Rees sandwich matrix can be normalized to all identities.
2. For each outside idempotent \(e\), left multiplication by \(e\) has a one-row image on \(K\), and right multiplication by \(e\) has a one-column image on \(K\).

To prove necessity, \(eKe\) contains the entire maximal subgroup of any element \(x\in eKe\) in its original \(K\)-coordinates: other elements in that subgroup are products \(xu\) and also \(v x\) with elements of the same subgroup, so multiplication by \(e\) on both sides fixes them. A group map injective on that subgroup is injective on each \(\mathcal H\)-class of \(K\): suitable fixed left/right multipliers in \(K\) map each \(\mathcal H\)-class bijectively onto it. Cancellation in the target group or simply equality preserved by multiplying proves the injection. Normalize the distinguished row and column of the Rees sandwich matrix to ones using the usual coordinate changes (right and left group scalings). In these normalized coordinates, for every sandwich entry \(P_{\lambda i}\), the product of idempotents \((i_0,1,\lambda)(i,1,\lambda_0)\) is \((i_0,P_{\lambda i},\lambda_0)\). Both this product and \((i_0,1,\lambda_0)\) have group image the identity, so injection on that \(\mathcal H\)-class gives \(P_{\lambda i}=1\). Thus \(K\) is rectangular.

Conversely, with all sandwich entries one, left/right multiplication on \(K\) by \(x\in S\) has a common group contribution independent of row and column. Indeed, the right action preserves row and the left action preserves column. Writing \(k=(i,g,\lambda)\) as a product of a fixed coordinate idempotent and a varying second factor shows \(kx=(i,g\,r_\lambda(x),F_x(\lambda))\); dually \(xk=(H_x(i),\ell_i(x)\,g,\lambda)\). The identity \((kx)k'=k(xk')\) gives \(r_\lambda(x)=\ell_j(x)\) for every \(\lambda,j\), denoted \(\phi(x)\). Associativity of the right action gives \(\phi(xy)=\phi(x)\phi(y)\), and on \(K\) this is the group coordinate. For idempotent \(e\), \(\phi(e)=1\); hence \(eKe=H_e(I)\times G\times F_e(\Lambda)\). Any two different \(\mathcal H\)-classes contain distinct idempotents whose images in any group are both the identity. This proves both the rank-one necessity and the sufficiency of the group coordinate when the row and column images are singletons. If there are no outside idempotents, the hypothesis of §2 is vacuous and the theorem already covers the case.
