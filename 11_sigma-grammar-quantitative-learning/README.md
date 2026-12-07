# Paper 11: The Complexity of Positive Evidence for Simple Tree Grammars: Local Groups and Fixed Signatures
Takayuki Kuriyama. TCS-oriented author-review draft; not submitted or externally refereed.

- [Current English TeX](main.tex) and [PDF](main.pdf), 27 pages. Build with `latexmk -pdf main.tex`.
- [日本語版 PDF](japanese/main_JP.pdf)・[TeX](japanese/main_JP.tex)・[底本とビルド方法](japanese/README.md)。英語版と定理・図表・文献番号が対応します。
- [Progress](PROGRESS.md), [source and proof audits](research/minimal/), and [prior research](research/).
- [Exact 26-page baseline and safe restore steps](archive/README.md); [full-text omission index](archive/OMITTED_INDEX.md).

- [Claude mock-review response](reviews/RESPONSE_TO_CLAUDE_2026-12-07.md).

- [Terminal-extension results and finite checks](research/non-lg-evidence/RESULT.md); the complete extension proof is now in Section 5 of the manuscript.

- [Fixed-branching results and census](research/fixed-branching/MANUSCRIPT_CHECKPOINT.md).

- [Complete minimal two-state dichotomy and reproduction](research/fixed-branching/MINIMAL_DICHOTOMY.md).

- [Pre-refactor 25-page snapshot](archive/pre-evidence-refactor-2026-12-07-c0dbfaa/README.md) and [two-hole obstruction check](research/fixed-branching/check_sort_two.py).

- [TCS #1 R1/R2-lens referee report on the 27-page draft (2026-12-07), with independent checks](reviews/tcs1_lens_2026-12-07/REVIEW_TCS1_LENS_2026-12-07.md).

## Citation cleanup (2026-12-07)

The English and Japanese sources retain only the public #1 preprint as a self-citation. The unpublished CFG-classification and regular-tree drafts are not relied on as references; the provenance of the regular-tree argument remains stated in the manuscript. Related manuscripts should be disclosed to an editor when relevant, and any overlapping results must be reconciled before separate submission. The checked-in English and Japanese PDFs predate this source revision and require rebuilding.
