# Response to the TCS #1-lens mock report on Paper 11

Compared against the report on the 27-page TeX at 42dc166. The report
recommended major revision. Its computations are independent mock-review
checks, not human peer review or proofs for unbounded n.

| Point | Action in this revision |
|---|---|
| M1: where the type is used | New Output-fibre exclusion lemma (§3): product refinement supplies a grammar for the smaller language, equal types preserve the filter, and exclusion applies to both evidence notions. The applications cite one lemma. The rectangle of two prefixes and two suffixes demonstrates failure of untyped substitution after filtering for every n ≥ 2 in the comb and alias examples; this is stronger than the finite observation. In the binary witnesses there are also type-sensitive cut comparisons. |
| M2: aliases rather than added algebraic power | The negative construction is an alias extension by old linear term operations and an old ground value. The positive translation semigroup and polynomial clone stay unchanged. The extension-stable dichotomy can equivalently quantify only over those alias extensions. The abstract states that the transformations must remain unchanged. |
| M3: scope and measures | Added a concrete infinite binary language on the XNOR side, a node/DAG/SLP table (rank-zero excluded tree has linear DAG size), and exact negated-projection witness-size and short-example formulas. The introduction distinguishes finite witness targets from an expressivity separation and motivates expanded size. |
| M4: formalize binary coding | Defined address roles, the marked positions of a ground cut/application, the application set and its projection to plug sets. The shared coding lemma now quantifies over these sets and separates identical/mirror exceptions from the singleton and whole-tag cases. Spelled out why the parser handles arbitrary prefixes and suffixes and the remaining tests concern fixed code junctions or interiors. The new check_local_gadgets.py checks phase maps, tag separation and the listed finite height tests independently of n. It is not a mechanical certificate of the global lemma or a substitute for the proof. |
| M5: unpublished unary upper bound | Demoted the unary comparison to an explicitly conditional discussion; neither part of the Main Theorem depends on the isolated-letter bound. The underlying argument remains available in §6.1; no assertion of independent proof was added. |
| M6: class and rank | Defined the fixed-alphabet class with parameter and rule-arity bounds. Stated the bounds on the binary and comb classes. The alias lower bound applies at all positive parameter bounds because outputs are unary and an operand with at least two holes necessarily retains a branching symbol. The native two-hole counterexample remains a scope warning, not a higher-rank impossibility theorem. |
| R1: definitions, references and reproducibility | Unified rule arity; distinguished productive pairs from generated base types; renamed colliding symbols in the regular-tree argument; removed the vacuous empty-sample aside; made the rank-zero extension of the LG upper-bound proof explicit. Shortened the redundant signature explanation and added primary literature on substitution, locking, tree recognizers and sample-size measures. Added stable links to independent review scripts and a finite local check. |
| R1: further compression | The revised proof is more explicit, and this version is 29 pages, not the suggested ~20. The comb argument is retained because it yields the explicit-output lower bound in §9 and the analytical filter comparison. A separate length pass could replace it there by a native witness, then move the older separation to supplementary material. |
| Submission gate | The AI declaration continues to mark author review and approval pending. No human refereeing or external submission is implied. |

Build: latexmk rebuilt the PDF with no undefined citations or references.
Rechecks include the supplied two-hole and untyped-filter controls, the
pair-graph census, the monadic regression driver, and the new finite
gadget check. The repo's complete n=1 NAND/NOR computation is the
reviewer's independently implemented bounded-level check, not a claim
of complete enumeration at n ≥ 2.

Primary citations checked: Clark–Eyraud §4.2.1 (JMLR), Kasprzik §3.1.3
(Trier technical report 12-4), Yoshinaka (Springer chapter bibliographic
record and abstract), Knuutila–Steinby (original article/DOI) and the
Springer volume metadata for Eyraud–Heinz–Yoshinaka.
