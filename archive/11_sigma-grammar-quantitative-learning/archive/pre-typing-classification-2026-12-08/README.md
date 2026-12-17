# Paper 11: The Complexity of Positive Evidence for Simple Tree Grammars: Local Groups and Fixed Signatures
Takayuki Kuriyama. TCS submission candidate for author approval; not submitted or journal-refereed.

- [Current English TeX](main.tex) and [PDF](main.pdf), 33 pages (including Appendices A and B). Build with `latexmk -pdf main.tex`, keeping `appendix-cyclic.tex` and `appendix-affine.tex` beside `main.tex`.
- [日本語版 PDF](japanese/main_JP.pdf)（33頁）・[TeX](japanese/main_JP.tex)・[底本とビルド方法](japanese/README.md)。英語版と定理・図表・文献番号が対応します。
- [TCS author checklist, draft highlights and cover letter](submission/tcs/).
- The full proofs of Theorems 8.1 and 8.2 are **Appendices A and B of the manuscript**, not a separately linked supplement. [Former stand-alone proof supplement and pre-integration originals](archive/pre-integral-appendix-2026-12-08/README.md).
- [Consolidation archive](archive/consolidated-2026-12-08/README.md): complete former Paper 10, the I&C versions and research, plus the pre-edit TCS English/Japanese TeX and PDFs. The old top-level Paper 10 directory is no longer tracked.
- [Proof sharpening report](research/sharpen-2026-12-08/REPORT.md), [next proof refinements](research/sharpen-2026-12-08/second_pass.md), and [exact pre-sharpen snapshot](archive/pre-sharpen-2026-12-08/).
- [Earlier tightening report](research/tighten-2026-12-08/REPORT.md), [native affine checks](research/native-affine-checks/) and [exact pre-tightening snapshot](archive/pre-tighten-2026-12-08/).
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
regular–monadic negated-projection separation. The complete fixed-signature proofs are incorporated in the same PDF;
the main body gives the proof mechanisms and the appended proofs give
the details. The complete nonaffine frontier and discarded material
are archival, not independent submissions. Two-leaf AND/OR is not treated in the submission candidate. No human referee audit or author
approval has been recorded.

## Rank-zero sharing update (2026-12-08)

Proposition 6.2 bounds rank-zero evidence under subtree sharing for every observer, and Corollary 6.3 turns every non-local-group observer into a regular–monadic separation in the subtree-DAG measure. The former tag-spacing lemma is now Lemma 7.4(ii). [Report](research/rank-zero-dag-2026-12-08/REPORT.md); [exact 34/32-page predecessor](archive/pre-dag-2026-12-08/).

## Compression (2026-12-08)

English 35→30 pages, Japanese 33→31, by rewriting only: no theorem, hypothesis or proof step was removed. Former Corollary 8.3 is now the last sentence of Corollary 6.3. [Report](research/compress-2026-12-08/REPORT.md); [exact 35/33-page predecessor](archive/pre-compress-2026-12-08/).

## Review fixes (2026-12-08)

Addresses the TCS-lens mock review: Definition 4.1 fixes the evidence measure, Proposition 6.3 shows that context sharing makes evidence polynomial for every observer, and the introduction relates the results to the string case of Paper 01. English 31→33 pages, Japanese 31→33. [Report](research/review-fixes-2026-12-08/REPORT.md); [exact predecessor](archive/pre-review-fixes-2026-12-08/).
