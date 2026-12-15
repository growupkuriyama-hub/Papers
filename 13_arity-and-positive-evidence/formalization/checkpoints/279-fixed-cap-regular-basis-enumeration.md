# 279 — Executable regular-basis and capped-domain enumeration

Stage 9 learning.tex, the algorithmic part of the fixed-cap corollary.
The bounded-expression list enumerator uses (l+1)^b exponent choices
for b fixed blocks, filters by length and regular-basis recognition,
and deduplicates before constructing products. It does not use
noncomputable Finset.toList or enumerate the whole alphabet to depth l.
The deduplicated list has length exactly the finite regular basis
cardinality. Adjoining singleton letters, the final domain list is
exactly the at-most-(2fc+2f+1) product domain restricted to length l,
and has at most (basis_card + alphabet_length + 1)^(2fc+2f+1) entries.

Lean 4.19 warning-as-error and four named axiom audits passed, with no
sorryAx. Regressions exercise repeated spellings and the zero-length
case. The basis is supplied by the existing uniform-reduction theorem;
this module does not re-prove that theorem. It establishes finite
enumeration with polynomial candidate count at fixed parameters, not
the end-to-end time bound for hypothesis reconstruction. Connect the
enumeration and normalization to the native enlarged operator next.
