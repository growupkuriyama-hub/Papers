# Word-only editorial audit · 2026-12-11

Base: `26c33593dda27668c2ec365eed90a3d770fb157e`. The review refers largely
to the pre-split Section 7, not the live Section 5. The old cancellation
number, generated-object terminology and general refinement proposition
left the active text with Result C; the earlier numbered doubling example
does not recur in the active model. Keep those archival sources untouched.

- Done: clarified the evidence measures and added a notation key; use
  `||G||` in both versions of the optional companion corollary.
- Done: make reconstruction monotonicity an unnumbered observation,
  move the exponential estimate to the lower bound as a scale comparison,
  and give the text learner a separate invariant, convergence and locking
  argument. No learner rule was changed.
- Next: divide the periodic shortening proof into named steps, localize
  its numerical estimates, rewrite both proof roadmaps in ordinary words,
  and check alignment and both PDFs.

- Done: split the proof of the repeated-letter lemma into six steps;
  replace the three seed terms with three levels of minimal marked subtrees.
  Explain the exact acceptance test before it is used to compare two
  exchanged derivations. Use the grid base beta and reserve D for block
  length. Keep the complete numerical derivation in Appendix B.
- Done: remove upfront jargon, define the block language and the
  transducer buffers locally, and state the nonunit-factor threshold
  argument with an explicit typing-only choice of q. Both A and B have
  the same statements as the base edition.
- Next: run the text-learner edge-case checks and final builds, review
  both PDFs, and open/merge a PR from the verified branch.

## Review map

| Point | Response in the active word-only manuscript |
| --- | --- |
| 1 | Former Section 7 is now Section 5. Six explicit proof steps follow the sequence of constructions. Appendix B derives the same coarse degree without interrupting the proof. |
| 2 | Plain-language roadmaps, three levels of marked subtrees in place of seed terminology, and local definitions of a sentinel, block slice, buffer, and code value. |
| 3 | The proof opens by explaining what the first step constructs. |
| 4 | The cancellation number and its forward-reference problem are already absent from the active text; the archived source is unchanged. |
| 5 | Remove redundant “fixed” while retaining the per-typing quantifier. Count the word in the recursively expanded English text before the bibliography (baseline 61, revised 18). |
| 6 | The semigroup is `S`, the scale-grid base is beta, and block letters are indexed by their idempotents. The acceptance modulus and block length have different symbols. |
| 7 | A size-notation key distinguishes the grammar size, ordinary and typed thicknesses, and distribution-representative length. Evidence cost charges the empty word once per occurrence. |
| 8 | No duplicate numbered doubling example or general refinement proposition remains in the live text. Keep the elementary exponential ceiling as a short scale comparison with Theorem A. State reconstruction monotonicity in prose. |
| 9 | The learner proof spells out the invariant, the cases with and without repeats on a text, the eventual exact rebuild, stabilization of the grammar, and the deliberate first repeat in the lock. |

Mathematical statements A/B and the degree are preserved. The proof makes
explicit why the nonunit-power argument works with intervening units
(`q = |S|+1` suffices), which orientation of the prefix ratios gives the
splice, and how the interchange length bound includes the accepting
context. These are justifications of existing steps, not additional
assumptions or changes to the algorithm. The existing archive remains
untouched. The immediately preceding edition can be recovered at the
base SHA above. No change to the submission or AI declaration status.

The finite checks cover 672 presentation orders, 18 explicit locks,
a prefix with no repeats, and a trigger control. The original finite
reconstruction checks cover 134 targets and 981 data subsets.
They supplement the paper proof; they do not establish convergence.

## Final local verification

- English: 24 pages; Japanese: 22 pages. Both built with latexmk, with
  no final reference, font, or box warnings. Checked page layout visually;
  the main theorem heading is kept with the first item.
- Alignment: 28 labels, 18 bibliography entries, 45 references and
  19 displayed formulas. Both proof texts retain the same derivation steps.
- Source, check script, and metadata are ready to merge. After merging,
  confirm the existing PDF workflow has refreshed both files on main.
