# Two-colour crossed doubling: paired cuts restore the frontier

**PROVED.** Let \(s(a)=1\) under any fixed finite monoid typing. In a reduced binary display of an \(s\)-substitutable \(L\), suppose the following useful recurrences are present up to level \(h\), with \(A_h\) reachable:
\[
 A_0\to a,\quad B_0\to a,\qquad
 A_i\to A_{i-1}B_{i-1},\quad B_i\to B_{i-1}A_{i-1}.
\]
Each label has a nonempty short yield \(u_i\) or \(v_i\) of length at most \(T'\), with arbitrary raw types. Then \(a^{2^h}\) at \(A_h\) has a pure distribution representative of polynomial length in grammar size, ordinary thickness and \(T'\). Other productions may be present. The same holds with \(A,B\) reversed.

This case need not satisfy the single-chain bounded-lag hypothesis: after selecting an \(A_j\) subtree on the first-child spine, the immediately remaining piece is \(B_j\), whose first-child spine contains no \(A\)-label; another large \(A\) cut cannot be directly packed as the next contiguous piece. Nor must the two families offer one common short-exit type. The remedy is to count **paired cuts**, rather than to identify the two labels or ignore the intervening \(B\)-material.

## 1. Packing and a scout commutation

At level \(j\ge1\), the beginning of the distinguished \(A_{j+1}\) parse is the consecutive pair of operands \(A_j B_{j-1}\); after them its next subtree is \(A_{j-1}\), by expanding \(B_j\). The pair has pure length \(w_j=3\cdot2^{j-1}\). Replacing both operands by their short exits gives a literal code \(c_j=u_jv_{j-1}\). A decreasing list of levels with gaps at least two can be packed contiguously as paired prefixes of \(A_h\): after level \(j\), the front of the remainder is \(A_{j-1}\), whose first-child spine contains the next needed \(A_{j'+1}\) when \(j'\le j-2\). The hanging suffix has \(O(h)\) operands (all descents and exposed second children, plus the partial paired expansions), which can use their short exits. Attach a short reaching context of \(A_h\).

Take \(P\) as in the first section of [the bounded-lag proof](BOUNDED_LAG_FRONTIERS.md#1-period-of-the-pure-letter). Choose the largest \(m\le h-3\) with \(2w_m\le P\), or \(h-3\) when \(P=\infty\); omit \(j=0\). An empty range gives either a small original length or a small period. In \(1,\ldots,m\) pigeonhole by the raw type of \(c_j\) and parity of \(j\). Discard the smallest level \(i_0\) of the chosen class as a scout, and call the smallest counted level \(j_*\). All counted weights are superincreasing, with total \(<P\).

Let \(\mu=c_{i_0}\), \(\eta=c_{j_*}\), and \(u=j_*-1\). The expanded \(B_{u+2}\) has consecutive level-\(u\) operands \(B_u,A_u,A_u,B_u\). That \(B_{u+2}\) occurs in \(A_{u+3}\) and hence in the top distinguished parse. Each adjacent \(A_u\) has the scout pair as a prefix because \(u=j_*-1\ge i_0+1\). Replacing either occurrence of the scout pair by \(\mu\) but leaving all else pure proves
\[
 \mu a^{2^u}\sim a^{2^u}\mu .
\]
The two factors share a context and the same type. No claim about a mixed pair across a grammar boundary is needed; both occurrences have the same indicated pair of operand labels.

## 2. Comparison and counting

The pure prefix interval for any counted \(c_j\) also contains the scout pair at its start; replacing that pair only proves \(c_j\sim \mu a^{w_j-w_{i_0}}\). In particular \(\eta\) inherits the commute at \(2^u\). Comparing the whole counted pair at \(j\) with replacing only the smaller pair of \(\eta\) at its start gives
\[
 c_j\sim \eta a^{w_j-w_{j_*}}\sim a^{w_j-w_{j_*}}\eta .
\]
The latter exponent is divisible by \(2^u\). Thus the same exactly-\(M\)-codes classification and count-preserving splice from [the earlier proof](BOUNDED_LAG_FRONTIERS.md#4-splice-at-a-count-preserving-cut) apply with value \(w_j\). The two fragments in each comparison share their complete context because only a specified prefix interval of a displayed pure derivation has changed, and all the compared short products have the selected raw type. There is no need for a composed pair to be a nonterminal of the original grammar.

The factorial count bounds \(M\) logarithmically in the input parameters, hence \(m\) logarithmically, since there are only \(2|S|\) type/parity classes and one omitted scout. If \(m=h-3\), then \(2^h\) is at most a fixed multiple of \(w_m\); otherwise \(P<2w_{m+1}=4w_m\). This proves the polynomial representative bound. For the nonrectangular nine-element case it rules out this crossed-doubling family even when the used transitions are not factorable and the exits in the two phases have disjoint types.
