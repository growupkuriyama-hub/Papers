# Level-varying width two has a polynomial bound

**PROVED.** In the exact level-varying width-two model of [the preceding proof](../fibre-phase-returns-2026-12-08/WIDTH_TWO.md), the \(a^{r^H}\) pure yield has a same-distribution representative of **polynomial** length in \(Q=N+H+T+T'+2\), for fixed finite monoid typing \(s\) with \(s(a)=1\) and fixed arity \(r\ge2\). Thus the previous quasi-polynomial bound improves to polynomial, without assuming a common raw exit type, fixed phase rules across levels, or a factorable reset-transition graph. The full nine-element benchmark for arbitrary grammars is not claimed.

## 1. Both ends have the same individual counting bound

Let \(P\) be the least positive period of \(a\) under full distribution equivalence, or \(\infty\). Take \(m=\max\{i\le H:2r^i\le P\}\), with \(m=H\) when \(P=\infty\). If the range is empty then \(P=1\). The following is applied inside the *same* live level-\(m\) descendant of the distinguished pure parse, reached, for example, by first children from the top. Denote its first-child spine by \(p_m,\ldots,p_0\) and its last-child spine by \(q_m,\ldots,q_0\).

Call level \(i\ge2\) left-good if the two-step expansion from \(p_i\) contains at least two copies of \(p_{i-2}\); define right-good at \(q_i\) with \(q_{i-2}\) in the same way. Let \(G_L,G_R\) be their counts. The [good-level bound](../fibre-phase-returns-2026-12-08/WIDTH_TWO.md#1-good-levels-with-two-step-return) gives \(G_L=O_{s,r}(\log Q)\) without using anything about the bad runs. Briefly, partition good levels by code type and index modulo three, pack the largest class in decreasing order (one lowest level kept as a scout), and put short exits in the hanging suffix. The two equal return sites commute the scout with the annotated lengths; differences of those commuting powers give canonical forms for the remaining codes. A count-preserving balanced splice and the period cutoff bound their number logarithmically. Reversal of every displayed word, accompanied by the opposite monoid typing, preserves substitutability, the pure period, grammar size and all length parameters. Applying exactly the same good-level bound to the reversed parse proves \(G_R=O_{s,r}(\log Q)\). In particular no right-side packing theorem with new constants is needed.

## 2. Two consecutive left failures require a right return

A left-bad level \(i\) has exactly one \(p_{i-1}\) among the \(r\) children of \(p_i\), at the first position. Indeed each occurrence of \(p_{i-1}\) would contribute its first child \(p_{i-2}\). Write \(\bar p_{i-1}\) for the other phase at that level. The remaining \(r-1\) children of \(p_i\) are all \(\bar p_{i-1}\). No child of \(\bar p_{i-1}\) can be \(p_{i-2}\), since that would supply a second copy of the leftmost two-step descendant of \(p_i\). **Width two now matters:** every child of \(\bar p_{i-1}\) is the other phase \(\bar p_{i-2}\). Thus \(\bar p_{i-1}\) has a homogeneous rule. Whenever it occurs on the right spine at a level \(\ge2\), that level is right-good: its identical children have identical last-child descendants, so the last two-step descendant occurs at least \(r\) times.

Take any pair of consecutive left-bad levels \(i,i-1\) with \(4\le i\le m\). At level \(i-1\) the right spine is in one of the two phases:

- If \(q_{i-1}=\bar p_{i-1}\), then the homogeneous rule from left-bad \(i\) makes level \(i-1\) right-good.
- If \(q_{i-1}=p_{i-1}\), left-bad \(i-1\) says that all but the first child of this label are the opposite phase, so its last child is \(q_{i-2}=\bar p_{i-2}\). The same left-bad \(i-1\) condition makes that opposite phase homogeneous, and then level \(i-2\) is right-good.

There are at least \(m-3-2G_L\) such pairs, since each left-good level excludes at most two indices from \(4,\ldots,m\). A given right-good level is charged by at most two pair indices (\(i-1\) or \(i-2\)). Therefore
\[
 m\le 3+2G_L+2G_R=O_{s,r}(\log Q).
\]
If \(m=H\), then \(r^H\) is polynomial. Otherwise \(P<2r^{m+1}\) is polynomial, and the pure period shortens every positive power of \(a\). This proves the result, including the constant-height edge cases.

## Consequences and limits

- The bound for the separate first-spine/bad-run proof lost a logarithm by estimating all bad runs individually. It is unnecessary once both extremes are used. The alternating bands from the preceding report really do limit the first-child count; they do not limit the combined counts.
- In \(K^1\) with one unit letter, if every live unit operand is covered by such a tower (or any already proved polynomial shortening criterion), the previous arbitrary-minimum finishing yields polynomial ordinary-size characteristic evidence and semantic locks for the specified standard operators. Without that operand hypothesis this is only a representative bound.
- The formal charging step uses that a phase other than \(p_i\) is unique; replacing it by an arbitrary alternative in width three does not prove the assertion. The geometry of left and right descendants is separate from the raw typing of the short exits, so the proof does not require factorability of reset transitions or commutativity of their groups.


## Mixed common arity across levels

The same polynomial theorem holds when both phases use the same arity \(r_i\) at level \(i\), with \(2\le r_i\le B\) and fixed \(B\), but \(r_i\) may vary with \(i\). Put \(n_i=\prod_{k=1}^i r_k\). The charging argument uses only at least two children and the unique opposite phase, so its inequality is unchanged. For the good-level proof, the two-step expansion at level \(i\) now has \(r_i r_{i-1}\) operands of common pure length \(n_{i-2}\). The code value \(w_i\) lies in \([n_{i-2},n_i)\), and each code uses fewer than \(B^2\) short exits. Indices spaced by at least three then have weights growing by a factor greater than two, since \(w_i\ge n_{i-2}\ge2n_j>2w_j\) for \(i\ge j+3\). The exact distance witnessing scout commutation is still the very same \(w_i\) (sum of the lengths preceding the repeated phase). Hence the good count and the reversed good count are still logarithmic. Cut off at the largest \(m\) with \(2n_m\le P\); when \(m<H\), \(P<2n_{m+1}\le2B^{m+1}\), and otherwise \(n_H\le B^H\). This gives the same polynomial conclusion. This extension does not assume arities constant across levels; it does need arities equal **between the two phases at a single level** for the common length and weight argument.
