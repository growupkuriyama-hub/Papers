# Paper 11: The Complexity of Positive Evidence for Simple Tree Grammars: Local Groups and Fixed Signatures
Takayuki Kuriyama. TCS submission candidate for author approval; not submitted or journal-refereed.

- [Current English TeX](main.tex) and [PDF](main.pdf), 25 pages. Build with `latexmk -pdf main.tex`.
- [日本語版 PDF](japanese/main_JP.pdf)・[TeX](japanese/main_JP.tex)・[底本とビルド方法](japanese/README.md)。英語版と定理・図表・文献番号が対応します。
- [TCS author checklist, draft highlights and cover letter](submission/tcs/).
- [Technical supplement: full fixed-signature proofs](submission/tcs/technical-supplement/positive-evidence-supplement.pdf), 10 pages; [source and reproducibility](submission/tcs/technical-supplement/).
- [Consolidation archive](archive/consolidated-2026-12-08/README.md): complete former Paper 10, the I&C versions and research, plus the pre-edit TCS English/Japanese TeX and PDFs. The old top-level Paper 10 directory is no longer tracked.
- [Progress](PROGRESS.md), [source and proof audits](research/minimal/), and [prior research](research/).
- [Exact 26-page baseline and safe restore steps](archive/README.md); [full-text omission index](archive/OMITTED_INDEX.md).

- [Claude mock-review response](reviews/RESPONSE_TO_CLAUDE_2026-12-07.md).

- [Terminal-extension results and finite checks](research/non-lg-evidence/RESULT.md); the complete extension proof is now in Section 5 of the manuscript.

- [Fixed-branching results and census](research/fixed-branching/MANUSCRIPT_CHECKPOINT.md).

- [Complete minimal two-state dichotomy and reproduction](research/fixed-branching/MINIMAL_DICHOTOMY.md).

- [Pre-refactor 25-page snapshot](archive/pre-evidence-refactor-2026-12-07-c0dbfaa/README.md) and [two-hole obstruction check](research/fixed-branching/check_sort_two.py).

- [TCS #1 R1/R2-lens referee report on the 27-page draft (2026-12-07), with independent checks](reviews/tcs1_lens_2026-12-07/REVIEW_TCS1_LENS_2026-12-07.md).

## Citation cleanup (2026-12-07)

The English and Japanese sources retain only the public #1 preprint as a self-citation. The unpublished CFG-classification and regular-tree drafts are not relied on as references; the provenance of the regular-tree argument remains stated in the manuscript. Related manuscripts should be disclosed to an editor when relevant, and any overlapping results must be reconciled before separate submission. Both checked-in PDFs have been rebuilt for the current TCS candidate.

## Consolidated TCS candidate (2026-12-08)

The manuscript separates the extension-stable local-group boundary
from the fixed-signature classification. The fixed-signature results
include the monadic one-permutation upper bound, an exact two-state affine
boundary, the exact minimal binary-plus-leaf boundary, and the
regular–monadic negated-projection separation. The full new fixed-signature
proofs are in the companion supplement; the substantive proof mechanisms
remain in the paper. The complete nonaffine frontier and discarded material
are archival, not independent submissions. The two-leaf AND/OR result is
an expanded-size lower bound only. No human referee audit or author
approval has been recorded.
