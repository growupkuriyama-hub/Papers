# A1 — positive normalization with rule thickness (complete lemma)

Base dff2b1ee634c0a212b3230f5709038fcd89c91ac (PDF refresh after PR #481). Let G be a trimmed CFG, possibly nullable, with rule thickness T=max(1,max_r min{|w|: a successful parse of w uses r}). For each productive nonterminal A write mu(A)=min{|w|: A=>*w}; for each positive-productive A write mu+(A)=min{|w|>0: A=>*w}. Then mu+(A)<=T, even when mu(A)=0.

Proof. For a rule r:A->alpha define m(r) as the number of written letters plus the sum of mu(B) over nonterminal occurrences on its RHS. Every successful use of r contributes at least m(r) letters to the sentence, so m(r)<=T. If mu(A)>0 the bound follows from any short use of a rule headed by A. Otherwise choose any finite positive derivation from A and follow a path to a terminal leaf. Along this path take the first rule r with m(r)>0; such a rule exists at the parent of the terminal leaf. Every earlier rule has m=0, hence writes no letters and all its children are nullable. Retain the path, replace every off-path child above r by epsilon, and fill every child of r by an ordinary shortest yield. The resulting positive A-yield has length exactly m(r)<=T. QED.

Isolate terminals and binarize each original production with private auxiliaries; each new production occurs in the expansion of some shortest successful use of its source rule, so binary grammar has size O(g), rule thickness at most T (including shared terminal helpers). Delete epsilon productions by retaining positive variants of unit/binary/letter productions, dropping nullable children and dropping empty RHSs. Each positive nonterminal language is exactly the original positive language by pruning/lifting derivations. Trim; positive minima remain <=T. There are at most four variants per binary rule. The normalized grammar has N=O(g), positive shortest yield bound tau<=T. Its own rule thickness is O(g(1+T)), not claimed <=T.

Conditional propagation pending independent audit of §5 and §7: Proposition 5.4 gives O_s(N^8 tau^3)=O_s(g^8 T^3) distribution names. O_s(g) typed rules and symbols, and short accepting contexts of O(gT) by a simple dependency path, imply O_s(g^9 T^3) evidence cost and semantic locking sequences. This establishes the missing normalization step for degree 12 in g+T; does not change degree 15 in Gamma=|G|+tau_G+2 by itself.

LaTeX (standalone lemma):
\begin{lemma}
Let \(G\) be a trimmed CFG of rule thickness \(T\), allowing
empty yields. Every nonterminal having a positive yield has one
of length at most \(T\).
\end{lemma}
\begin{proof}
Put \(\mu(B)=\min\{|u|:B\Rightarrow^*u\}\).
For a production \(r\) let \(m(r)\) be its number of terminal
letters plus the sum of \(\mu(B)\) over its child occurrences.
A shortest successful use of \(r\) shows \(m(r)\le T\).
In any positive derivation from the given nonterminal, follow
a path to a terminal leaf and stop at the first production \(r\)
with \(m(r)>0\). Every earlier production writes no letters
and all its children are nullable. Replace their off-path
children by empty yields and the children of \(r\) by shortest
yields. The resulting positive yield has length \(m(r)\le T\).
\end{proof}
