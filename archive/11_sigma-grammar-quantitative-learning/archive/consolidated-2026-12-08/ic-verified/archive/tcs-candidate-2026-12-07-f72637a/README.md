# TCS candidate snapshot

Byte-exact English and Japanese sources and tracked PDFs from Papers commit
`f72637a7303f90e14336f94881a6bf383ff00b28`. The archived English PDF
has 27 pages and the Japanese PDF has 25. The PDFs precede the final
self-citation edit `17d1cf26`; rebuild from the archived TeX to see that
edit. The original tracked PDFs are intentionally not replaced.

Copy this directory to a scratch directory. Run
`latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex` there.
In its `japanese/`, use XeLaTeX with Noto Serif CJK JP (see the copied
Japanese README), then run `python3 check_alignment.py`. For exact
restoration, copy back the unrecompiled TeX/PDF files on a new branch.
The checksums below refer to the recorded versions, not regenerated PDFs.

Related material at the same baseline commit: Paper 11's
`research/native-coding-reproduction/` (native coding checks) and
`formalization/` (coverage of the characteristic-sample and output-fibre
results; see its README and COVERAGE). Neither is altered or duplicated here.
