# Fixed phase substitutions: a returning prefix suffices

**PROVED.** Let \(s(a)=1\) in a fixed finite monoid typing and let \(L\) be an \(s\)-substitutable context-free language. In its display grammar suppose there is a distinguished family at levels \(0,\ldots,H\), with fixed phase alphabet \(P\), abstract substitution \(\sigma:P\to P^+\), and rules
\[
 X_{p,0}\to a,\qquad
 X_{p,i}\to X_{u_1,i-1}\cdots X_{u_k,i-1}
 \quad\text{if }\sigma(p)=u_1\cdots u_k .
\]
Assume \(2\le|\sigma(p)|\le b\), and all relevant labels have a nonempty short exit of length at most \(T'\) of arbitrary raw type. A root \(X_{r,H}\) is live in the display. Then its pure yield \(a^{|\sigma^H(r)|}\) has a polynomially short pure distribution representative in either of the following cases:

1. The substitution is uniform (the outgoing arity is fixed), with an arbitrary phase graph, including reducible or periodic graphs.
2. The reachable phase graph of \(r\) is strongly connected, allowing nonuniform arities.

Constants depend on the fixed substitution and typing. Other grammar rules are allowed. No equality of the exit types is assumed. This extends the two-colour crossed-doubling case to arbitrary fixed phase systems under these conditions, and allows the nonrectangular nine-element monoid with all reset transitions.

## 1. A live phase with two equal return sites

For a uniform system choose a reachable sink strongly connected component of the occurrence graph (edges are ordered child positions, with multiplicity). In the strongly connected case take the whole reachable graph. In this closed component the first-child function has a cycle. Choose a phase \(p\) on it and a route from \(r\) to \(p\) of length \(l\) bounded by twice the number of phases. At any \(H\ge l\) this route identifies a live \(X_{p,H-l}\) in the actual grammar derivation, not an added production.

Let \(d_1\) be the first-child cycle length of \(p\). Use the second child position of \(p\) and then a route in the component back to \(p\), yielding a second, ordered return path of length \(d_2\ge1\). The first-child path repeated \(d_2\) times, and this second path repeated \(d_1\) times, are different paths of length \(D=d_1d_2\) ending in \(p\). Hence \(\tau=\sigma^D\) has an expansion \(\tau(p)=v p w\) with \(v\) beginning in \(p\) and the displayed \(p\) being at least the second occurrence. Both \(D\) and \(|\tau(p)|\) are constants.

Write \(H-l=r_0+Dn\) with \(0\le r_0<D\). Work at original levels \(r_0+Di\), \(i=0,\dots,n\). The pure yield of a phase \(x\) at level \(i\) is \(a^{|\sigma^{r_0+Di}(x)|}\). At level \(i<n\) of the \(p\)-tower, take the consecutive collection of operands spelling \(v\) in the expansion of \(p_{i+1}\). Replacing these operands by their short exits gives a literal code \(c_i\) of length \(\le |v|T'\), with annotated value
\[
 w_i=|\sigma^{r_0+Di}(v)|.
\]
The next operand is \(p_i\), and \(w_{i+1}\) is between \(2^D w_i\) and \(b^D w_i\). These bounds use the growth of every letter incident under \(\sigma\), not equality of lengths of different phases.

## 2. Genuine prefix packing

A decreasing list of selected levels \(i<n\) packs into one contiguous prefix of the \(p_n\)-parse: descend through the very first phase \(p\) to the first requested macro-level, use the code \(v\) there, and continue from the next operand \(p_i\). That operand leads by its first-child spine to the next code level. Until the last cut all untouched material is on the hanging suffix. There are at most \(O(n b^D)\) such operands, since total descent is at most \(n\) macro steps and each cut exposes at most \(b^D\) operands. Give each a short exit and use a short reaching context in the original display. The observed sentence consisting of the chosen block of codes and this fixed material has length polynomial in grammar size, ordinary thickness and \(T'\). This addresses the precise point where deeply alternating individual exits can fail to form a contiguous prefix.

## 3. Compare the code values and force a small period or a small yield

Let \(P_a\) be the least pure positive period or infinity, in the sense of [the bounded-lag proof](../fibre-nonrectangular-2026-12-08/BOUNDED_LAG_FRONTIERS.md#1-period-of-the-pure-letter). Choose the largest \(m<n\) with \(2w_m\le P_a\), or \(n-1\) for infinity. An empty range gives either bounded height or bounded period. Among \(0,\ldots,m\) pick a largest class of identical raw short-code type. Reserve its lowest level \(i_0\) as a scout, counting the other \(M\) levels. The counted weights are superincreasing and their sum is less than \(2 w_m\le P_a\). If \(M<6\), then \(m\) is already bounded by a constant depending on the typing.

Let \(\mu=c_{i_0}\). For every counted \(i>i_0\), the first \(p_i\) and the returned \(p_i\) in \(p_{i+1}\) both contain the scout prefix \(v\) at its own level. Their start distance is exactly \(w_i\). Select the scout code in just the first occurrence or just the second; \(\mu a^{w_i}\) and \(a^{w_i}\mu\) then have the same type in a common accepting context. Hence \(\mu\) commutes with these powers of \(a\) up to full distribution equivalence. It commutes with their positive differences too, by the same cancellation argument as in [the previous proof](../fibre-nonrectangular-2026-12-08/BOUNDED_LAG_FRONTIERS.md#3-commuting-offsets-without-a-group-residue-correction): keep the common prefix in the context and use the equal raw type.

Let \(i_*\) be the smallest counted level and \(\eta=c_{i_*}\). Its code region has the scout region as a prefix, so replacing the region all at once or only the scout prefix gives \(\eta\sim \mu a^{w_{i_*}-w_{i_0}}\). Thus \(\eta\) inherits commutation with the difference powers. For each higher counted code, its own region likewise contains the reference prefix; comparing replacements shows \(c_i\sim a^{w_i-w_{i_*}}\eta\). These prefix regions are not assumed to be individual nonterminals: they are contiguous collections of displayed operands, and the comparison changes only the indicated region while leaving the same outer material. The raw types agree by the chosen class and the unit property of \(a\).

Now the [count-preserving splice](../fibre-nonrectangular-2026-12-08/BOUNDED_LAG_FRONTIERS.md#4-splice-at-a-count-preserving-cut) applies exactly: a sequence of \(M\) codes has a canonical form \(a^{V-Mw_{i_*}}\eta^M\), so splicing with the full count unchanged and the same recorded boundary fragments cannot change its annotated value by a positive magnitude smaller than \(P_a\). The balanced-node records bound \(M\), and hence \(m\), logarithmically in the input parameters. If \(m<n-1\), then \(P_a<2b^D w_m\) is polynomial and all pure powers shorten. If \(m=n-1\), then \(|\sigma^{H-l}(p)|\le b^D w_m\) is itself polynomial because \(v\) contains \(p\) and one more macro-step expands each leaf by at most \(b^D\). The small-height cases are immediate.

Finally, in the uniform case the root pure length is a fixed factor (arity to the power \(l\)) larger than the live subroot's pure length. In the nonuniform strongly connected case, choose a route \(p\leadsto r\) of bounded length \(e\). Then \(|\sigma^H(r)|\le |\sigma^{H+e}(p)|\le b^{l+e}|\sigma^{H-l}(p)|\). Thus the whole root is short in the latter regime as well. This establishes the two claims.

## Limit

For arbitrary nonuniform reducible systems the sink phase may have much slower growth than the original phase. In particular a branching component's first child can always leave that component; return paths may then exist internally but not as a returning **prefix** whose recursive descent leaves no long gap. Therefore the proof does not automatically cover all nonuniform reducible systems, let alone arbitrary CFGs. In a \(K^1\) typing, the previously proved arbitrary-minimum finishing gives polynomial total evidence once each live unit operand is covered by this or another shortening theorem.
