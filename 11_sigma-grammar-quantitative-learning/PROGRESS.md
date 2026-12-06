# PROGRESS

Last verified remote SHA before the commit adding this line: cd819daa02dd (branch 11/claude-sigma-quantitative-2026-12-06).
Base: main 7b0a05c0ae2e194cf2a255ec232ef69a8a55ea7d; paper 10 main.tex blob 003f45ea2eebc29983867defca2a2675f7d8f18f.

## State (2026-12-07 JST)
- main.tex (English, master) compiles with pdfLaTeX/latexmk, 22 pages, no overfull boxes, no undefined refs.
  main.pdf is in sync with main.tex at the commit that contains this file (sha256 prefix of main.pdf: ce110b74613f3d61; of main.tex: c0df99b99e252fc4).
- Proven (CHECKED-LOCAL only; no independent audit): see research/LEDGER.md (T1-T7, P1-P10, L1-L3, C1-C2, E1-E2).
- New results (relative to papers 10, 02-v3, 02-v4, Yoshinaka 2015):
  1. thm:cftg-poly / thm:dichotomy: lift of a tree typing to simple CFTGs; polynomial iff all basic translations bijective
     (for observers with at least one bijective translation). Non-lifting example: affine Z2 with constant op.
  2. prop:lg-kappa / cor:lg-iff: S in LG iff finite cancellation number on positive types (strings, tuples, trees);
     gives reps linear in mu*theta (CFG, MCFG) -- same shape as 02-v3 / 02-v4 bounds, new uniform proof (f>=2 nonabelian
     still uses the 02-v4 block lemma).
  3. prop:empty: empty components make the trivial fresh-identity typing exponential at fan-out 2.
  4. thm:charsample with tau_rep; ex:detour (tau exponential, tau_rep constant).
  5. cor:nonlifting(iii): semigroup observers with a bijective translation lift polynomially iff group;
     right-zero (rightmost-leaf) observer: polynomial for RTG/CFG, exponential for monadic simple CFTG (TAG-like).
  6. Appendix A re-proves the lemmas borrowed from paper 10 (word form, conjugation identity, LG facts).
- Refuted / corrected during the session: contexts must be function representations (term-contexts make CON(d) infinite);
  the first version of prop:lg-kappa ignored several close components of one variable (merging templates) -> clusters.
- Open: q:cftg (observers without bijective translation); learning-level lower bound for CFTG non-lifting;
  structural condition for transferring conjunctive lower bounds (Section 7.2).

## Next concrete operations
1. Independent audit (another model/human) of thm:cftg-poly (pattern lemma, Mirsky split, power-algebra cancellation),
   prop:lg-kappa (cluster counting, Rees formulas), thm:charsample.
2. Q1: restricted kappa with bases = non-identity types; try LG-window argument on chains in M_h^+.
3. CFTG learning lower bound: unary alphabets, fresh-identity typing of the identity context, compare with 02-v3 U_1
   two-letter targets; check suffix (sort-0) substitutability. Notes in research/attempts/D_cftg_lower_bound.md.
4. Japanese translation after mathematical core is fixed.


## Round 2 manuscript checkpoint (29 pages)
- Verified predecessor: `58165033174cc5aeef72793c8b64250369888fe0`. Title: The Size of Positive Evidence for Many-Sorted Grammars.
- English 29-page draft compiled with no warnings or unresolved references; 64 labels. Expected blobs: TeX `45d3834a9dce7a4cbe368148ad58ac71b75a2672`, PDF `9ef87570a32057a1d33ccdb362ca8d52cf5a9896`.
- Core: guarded-comb positive data separation, unary and at-most-five-state typed-thickness dichotomies, minimal-ideal projection criterion and restricted-cancellation decision procedure. The six-state halfway-overlap example and its layered upper bound are in B7, not claimed in the PDF.
- Next: (1) prove or disprove polynomial lifted thickness for the general six-state rank-four half-overlap case; (2) finish comparison with the full Kasprzik–Yoshinaka paper if an authorized free copy is available; (3) independently prove or demote the MCFG block-lemma-dependent section. No author approval, external review, or submission.

## Round 2: compressed evidence
- Verified parent: c69dff8d2737e536d714683c3f2b2e22796e1c00.
- CHECKED-LOCAL: every characteristic sample constructed from a typed refinement admits a polynomial-size signature-native straight-line program (without additivity), despite exponential expanded/subtree-DAG evidence for the guarded combs. No algorithmic update-time claim. See research/round2/C1_COMPRESSED_EVIDENCE.md. The PDF still precedes C1.
