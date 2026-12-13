# A2 — decouple site supply from site length in Lemma 5.2

Base period.tex @ dff2b1ee634c0a212b3230f5709038fcd89c91ac.

Keep F=(2h+1)(B+2) and the disjoint lots of F aligned copies. The cover by <=2h+1 maximal whole subtrees guarantees a whole subtree of length >=b(B+2), b=|A|. **Within that subtree descend to an inclusion-minimal descendant whose yield still has >=b(B+2) letters.** Positive binary rules imply its yield has strictly fewer than 2b(B+2) letters: it cannot be a letter leaf or a unit node, and both children have smaller yield than the threshold. Round its ends outward to copy boundaries within the same lot. It contains at least B whole copies and its rounded length is <2b(B+3). Realize a minimal k on B consecutive copies as in the existing proof. The resulting site is no longer than the original. All site grouping, grafting, disjoint gaps, factorization forest and triple counting remain unchanged.

The common shortest site word now satisfies |z|<2b(B+3), NOT merely |z|<=bF. The number of sites is unchanged, n=Omega(U/(NF)). In Two halves each short half has length <=r(2b(B+3)+H0). Thus in Crossing two splits the full word length is <=4r(2b(B+3)+H0)+2b(B+3)+2H0+N tau. Set Q'=B+H0+N tau+3, U=ceil(C N^2 F (Q')^2). The original crossing lemma forces U=O(N^2 F (Q')^2) with a constant independent of C, contradiction for sufficiently large C. The induction on E(J) still works.

In Proposition 5.4 h=O_s(N), B=O_s(N tau); F=O_s(N^2 tau), Q'=O_s(N tau). Therefore U=O_s(N^6 tau^3), and distribution representative length is O_s(N^6 tau^3), improving N^8 tau^3 by N^2. This uses no improvement of Crossing.

Together with A1 and §7.3 (subject to full audit of inherited hypotheses), cost is O_s(g^7 T^3), degree 10 in g+T, and O_s(Gamma^13), improving the old degree 15 in the original scale independently. The normalization bound tau<=T is for original rule thickness, not normalized rule thickness.

LaTeX replacement in Lemma 5.2:
\[
 F=(2h+1)(B+2),\quad Q=B+H_0+N\tau+3,\quad
 U=\lceil CN^2FQ^2\rceil .
\]
Within the whole subtree supplied by the cover, choose a minimal
descendant whose yield has at least \(b(B+2)\) letters. It has two
children, each of yield length less than \(b(B+2)\), since it is
neither a letter leaf nor a unit node. Its yield therefore has
length less than \(2b(B+2)\). Rounding both ends outwards stays
inside the lot and yields a site of length less than \(2b(B+3)\).
The site contains at least \(B\) whole copies. [Continue existing
minimal-idempotent construction and grouping, replacing bF by
2b(B+3) in every subsequent length estimate.]

In Proposition 5.4 replace the last computation by
\[
 F=O_s(N^2\tau),\quad Q=O_s(N\tau),\quad
 U=O_s(N^6\tau^3).
\]
