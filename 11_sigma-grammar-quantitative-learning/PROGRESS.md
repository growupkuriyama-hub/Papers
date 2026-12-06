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

## Round 2 manuscript checkpoint
- Verified parent before commit: f5648ceefea8d5abd9dad6e9e8a41dbfd86ef8d5.
- English title: The Size of Positive Evidence for Many-Sorted Grammars. Compiled 27-page TeX/PDF without warnings or unresolved references, 62 labels. Expected blob hashes: TeX `7e7a14ce90b6f3c7104a8ee23f4fab3444eec5dd`, PDF `f4cf720fbeff8d4972426308d83eecc826409fe2`.
- New main results: guarded binary combs (evidence and subtree-DAG separation); arbitrary unary and ≤3-state typed-thickness dichotomies; effective restricted cancellation test. These are local proofs, not author verification.
- Next: look for a four-state different-image/different-kernel observer with LG and polynomial RTG thickness; seek a lifted counterexample or prove an upper criterion. Separately complete source audit and MCFG independence review. No Japanese translation until core is stable.

## Round 2: five-state classification
- Verified parent: eb32867cd91a9ee9e49151ba7eb349b90b3589a0.
- CHECKED-LOCAL: the minimal-ideal block proof extends to exactly two projected images with overlap below half their size. This resolves the possible rank-three case on five states, completing the lifted typed-thickness boundary for **at most five states**, see research/round2/B5_MINIMAL_IDEAL_PAIRS.md and B6_TWO_OVERLAPPING_IMAGES.md. The 27-page PDF precedes these proofs.
- Next: integrate and recompile, run a direct finite transformation-semigroup audit, then inspect the first uncovered cases (six states).
