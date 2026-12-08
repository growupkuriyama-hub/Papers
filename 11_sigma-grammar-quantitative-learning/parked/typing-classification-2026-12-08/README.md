# Parked before the fixed-typing rewrite

Baseline: `4b2e6e2ca5547c628806d2b5e5c61eabeb24ebe9`.
The [complete English and Japanese snapshot](../../archive/pre-typing-classification-2026-12-08/)
contains the matching main sources, English and Japanese PDFs, both appendices,
and the Japanese alignment checker. The snapshot README files are the
original bytes, so their former repository-relative links may require
restoring the original directory layout.

- [English Sections 6–8](native-and-sharing-en.tex): exactly lines 1093–1807
  inclusive of the baseline English source. This is an excerpt, not standalone TeX.
- [English former string relation](relation-to-strings-en.tex): exactly lines
  172–202; [Japanese counterpart](relation-to-strings-ja.tex): exactly lines
  30–32 from the original introduction section.
- English [Appendix A](appendix-cyclic.tex), [Appendix B](appendix-affine.tex):
  original standalone input units, without the preamble. The `japanese/`
  directory here retains the original Japanese input units for these appendices
  and the parked native/sharing sections. It also retains the old combined
  conclusion/disclosure input because those boundaries are not standalone files.

For a standalone rebuild, use the **complete** snapshot, not these excerpts.
Build its English `main.tex` with `latexmk -pdf main.tex`; from its
`japanese/` directory use `latexmk -xelatex main_JP.tex`. Use the
snapshot's Japanese checker with the snapshot's adjacent English source.
To restore into the active manuscript, copy the matching original EN/JA
entrypoints and inputs together from the snapshot; archive the replacement
draft first. For selective reinsertion, restore dependencies and update
cross-references and the bilingual pins rather than assuming old section
numbers are still current.

These files are historical, not results claimed in the fixed-typing manuscript.
See the [omission index](../../archive/OMITTED_INDEX.md) for old labels.
