# Short representatives along bounded-lag pure recurrences

**PROVED.** Let \(s:\Sigma^+\to S\) be a fixed finite monoid typing and \(s(a)=1\). Let \(L\) be an \(s\)-substitutable context-free language, not necessarily finite. Its reduced CFG has \(N\) nonterminals after binary normalization, with every live nonterminal having a shortest yield of length at most \(T\ge1\). Suppose a live label \(X_h\) belongs to a distinguished family \(X_0,\ldots,X_h\) with a terminal rule \(X_0\to a\) and useful rules
\[
 X_i\to X_{i-1} X_{j_{i,2}}\cdots X_{j_{i,r_i}},
 \qquad
 2\le r_i\le B,\qquad
 \max(0,i-C)\le j_{i,k}\le i-1 .
\]
Here \(B,C\ge1\) are fixed and the indicated rules may sit inside a larger display. Set \(\ell_0=1\) and recursively let \(\ell_i\) be the pure yield length of the distinguished recursive parse from \(X_i\). Assume each original \(X_i\) has a **nonempty** short yield \(v_i\) of length at most \(T'\ge1\), of any raw type. The pure word \(a^{\ell_h}\) has a same-type distribution representative of length polynomial in \(N+h+T+T'\), with degree depending only on \(B,C,S\). This is independent of the rank or even the Rees form of the minimal ideal. The result applies to mixed-radix doubling and the Fibonacci recurrence, including the 9-element nonrectangular monoid with **all** reset transitions used.

One can count the indicated rules before binarizing them; the two needed parameters \(N,T\) are those of a binary grammar for splicing and reaching, whereas packing uses the original bounded-arity derivation. The marked occurrence is live in that same grammar. A positive-length version is immediate for grammars without empty rules. If short exits are available at every \(X_j\) then the conclusion applies to each prefix of the distinguished family.

## 1. Period of the pure letter

Write \(\sim\) for equality of two-sided distributions in \(L\). For each \(d>0\) call it a period if \(a\sim a^{1+d}\). Let \(P\) be the least positive period or \(\infty\) if none exists. When \(P<\infty\), any positive pure word is equivalent to one of length at most \(P\), by congruence. In a finite language \(P=\infty\), since \(a\) occurs in the live parse and any positive period would create arbitrarily long accepted sentences.

For any fixed nonempty \(z\), if \(a^u z\) and \(a^{u+d}z\) occur in a common context with \(d>0\), then \(d\) is a pure period. Indeed placing \(a^u\) in the exterior context leaves \(z\) and \(a^dz\) sharing a context and the same type (the type of \(a\) is the monoid identity). They are therefore equivalent, and a context of \(z\) also accepts \(a^dz,a^{2d}z\). Keeping the first \(d-1\) letters and the trailing \(z\) in the exterior context gives a common accepting context of \(a,a^{d+1}\).

## 2. Assemble a same-type prefix at separated scales

The length sequence is increasing with \(\ell_{i+1}\le B\ell_i\) and \(\ell_{i+C}\ge2\ell_i\) when defined: the last of those \(C\) rules has both its first child and a further child of length at least \(\ell_i\). Put \(m\) equal to the largest index at most \(h-1\) with \(2\ell_m\le P\); if \(P=\infty\), use \(m=h-1\), and if there is no such index the conclusion is immediate (\(h=0\) or \(P=1\)). Among levels \(0,\ldots,m\), pigeonhole by raw type \(s(v_i)\) and residue \(i\bmod C\). Their number in one class is at least \((m+1)/(C|S|)\). Use the first level \(i_0\) of that class as a scout, and count the remaining \(M\) levels. They have gaps at least \(C\), hence the increasing weights \(\ell_j\) there are superincreasing and have total less than \(2\ell_m\), in particular less than \(P\). Cases \(M<6\) directly bound \(m\) by a fixed constant; below assume \(M\ge6\).

Pack these chosen nodes into a **contiguous prefix** of the distinguished parse of \(X_h\) in order of decreasing indices. Descend via the first child to the largest chosen \(X_j\). Immediately after selecting that entire subtree, the next available piece is a second child of \(X_{j+1}\), whose level is at least \(j+1-C\). The next selected level is at most \(j-C\), so this first remaining piece has a first-child descent to the desired level. Repeat. Stop after the smallest selected level. The unselected suffix consists of at most \((B-1)h\) hanging subtrees: each descent step exposes at most \(B-1\) second and later children, and altogether at most \(h\) steps are taken, since the level of the next available piece is at most that of the just-selected piece. Replace every suffix subtree by its short yield, obtaining a fixed suffix \(Q\). At the selected nodes use the exits \(v_j\). The left and right original reaching context of \(X_h\) can be chosen of total length at most \((N-1)T\) by using a shortest reaching path with ordinary short side branches. Thus the sentence made from these codes and fixed material is of polynomial length, even if the pure parse is exponentially long.

## 3. Commuting offsets without a group-residue correction

Let \(\mu=v_{i_0}\), and let \(j_*\) be the smallest counted level with \(\eta=v_{j_*}\). For every counted level \(j\), the distinguished rule of \(X_{j+1}\) has a first child \(X_j\) and a second child of level at least \(j+1-C> i_0\). Both have a leftmost \(X_{i_0}\). Their start distance is \(\ell_j\). Replace one or the other by \(\mu\); the compared factors \(\mu a^{\ell_j}\) and \(a^{\ell_j}\mu\) share an accepting exterior context and have equal type. Thus \(\mu\) commutes with all \(\ell_j\) in the full distribution congruence, with nonempty distribution of these factors.

If \(j>j_*\), it also commutes with \(a^{\ell_j-\ell_{j_*}}\). Indeed for two commuting distances \(r>p>0\) with nonempty distribution,
\[
 a^p(a^{r-p}\mu)=a^r\mu\sim\mu a^r\sim a^p(\mu a^{r-p});
\]
keep the common prefix in the accepting context, then use equal raw types on the suffixes. In the pure \(X_{j_*}\) occurrence, comparing its short exit \(\eta\) with replacing only its leftmost \(X_{i_0}\) gives \(\eta\sim\mu a^{\ell_{j_*}-\ell_{i_0}}\). Consequently \(\eta\) commutes with the same difference lengths. Comparing at each \(X_j\) its ordinary exit with replacement of its leftmost \(X_{j_*}\) gives
\[
 v_j\sim\eta a^{\ell_j-\ell_{j_*}}
     \sim a^{\ell_j-\ell_{j_*}}\eta.
\]
The equal-type comparisons are legitimate because the chosen exits have the same raw type and \(a\) is the unit. Thus any sequence of exactly \(M\) counted codes (repetitions allowed) of total annotated value \(V\), with value \(\ell_j\) assigned to \(v_j\), is equivalent to \(a^{V-M\ell_{j_*}}\eta^M\). No idempotence assumption on the short exits, or group correction from an outside sentinel, is needed. In a fixed accepting context for the original selected product, any such product whose total value differs from the original by a nonzero number of magnitude \(<P\) is rejected by §1.

## 4. Splice at a count-preserving cut

Permuting the original selected codes does not change their distribution, so all \(M!\) annotated permutations followed by the fixed \(Q\) in the same exterior context give accepted words. Choose a binary derivation for each. A balanced-node interval \([p,q)\) containing between \(M/3\) (exclusive) and \(2M/3\) (inclusive) of the marked code starts exists by following the heavier child; unit steps need no special treatment. Record its label, \(p,q\), the label and offset of any code cut at each endpoint, **and the number of complete selected codes in the interval**. A splicing record uses at most
\[
 N(m_{\rm len}+1)^2(MT'+1)^2(M+1)
\]
possibilities, with \(m_{\rm len}\) the common short sentence length. The fixed suffix and exterior words have the same positions for all permutations. If two records agree, splice their matching grammar subtrees. Cut literal codes rejoin, and the fixed material is unchanged. The complete-code count ensures the resulting product has exactly \(M\) codes, even when the set of inside indices has changed. Its total annotated value changes by the difference of the two corresponding subset sums, of magnitude less than \(P\). Acceptance requires the difference to vanish, hence the sets agree by superincrease.

The number \(j\) of complete codes is between \(\lfloor M/3\rfloor\) and \(\lfloor2M/3\rfloor\). For a fixed record and its fixed set, at most \(j!(M-j+1)!\) permutations put that set contiguously in the interval. The number of necessary records is therefore at least
\[
 \frac{\min_j \binom{M+1}{j}}{M+1}
 \ \ge\
 \frac{3^{\lfloor M/3\rfloor}}{M+1}.
\]
This is unchanged if several short literal exits coincide: code indices are annotations on positions, and the splice compares the annotated total values. The record count is polynomial in \(N+h+T+T'\) and is at least exponential in \(M\), so \(M=O(\log(N+h+T+T'+2))\). By the pigeonhole bound \(m=O_{C,S}(\log(N+h+T+T'+2))\). Finally, if \(m=h-1\), then \(\ell_h\le B^{m+1}\) is polynomial. Otherwise \(P<2\ell_{m+1}\le2B^{m+1}\), so the pure period gives a representative of polynomial length. This proves the theorem.

## Consequences and exact limitation

For \(K^1\), combine the short unit representatives with the prior arbitrary-minimum anchor argument to obtain short representatives of every \(K\)-type, **when every live operand admitting a unit yield has this form for some such pure yield**. Since any two positive unit yields of a fixed label share a context and type, it suffices to shorten one. The usual typed-thickness witness route then gives polynomial evidence. The result rules out the whole bounded-lag recurrence family as a source of an exponential unit obstruction, not just the few depth-four grammars tested in the preceding round.

The proof does not assert that an arbitrary pure derivation has a bounded-lag spine: a large right child can have labels completely different from the selected left family. The packing also needs an actual contiguous frontier and simultaneously short suffix, not merely a high Strahler number or many large subtrees. This is the remaining combinatorial issue for nonspecial grammars.

The argument also gives the explicit qualitative dependence
\[
 \ell_{\mathrm{rep}}
 \le B^{\,O(C\,|S|\,\log(N+B+h+T+T'+2))}.
\]
The logarithm comes only from the record count and the \(C|S|\) penalty from pigeonholing; this displays a quasi-polynomial regime for logarithmic lag, fixed branching and fixed typing. The proof uses a direct, marked interchange of CFG subtrees, related to the classical [Ogden–Ross–Winklmann interchange lemma](https://epubs.siam.org/doi/abs/10.1137/0214031), not an application of that theorem with constants left implicit: the code-count and boundary annotations are necessary for the raw-type and value equalities here.
