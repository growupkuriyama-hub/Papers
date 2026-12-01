# Paper 09 external theorem interfaces — phase 92 (2026-12-01 JST)

Fixed manuscript: main commit 2d58e048d95b8d84658491e2ba285cb338d090b8,
TeX blob 2204a7609a9ad6956ffd6718b1c0a94713041612.
The author PDFs were directly reopened and checked in phase 90:
KY2017 PDF page 7 (Theorems 3–6), WoLLIC2023 PDF pages 12–15
(Algorithm 3, Theorems 7–8 and property (d dagger prime)).
Page screenshot requests for zero-indexed pages 6 (KY) and 12,14
(WoLLIC) returned cache miss. This is text-based source confirmation.

## Kanazawa and Yoshinaka (LATA 2017)
Author copy: https://makotokanazawa.ws.hosei.ac.jp/publications/swvwfckp.pdf
DOI: 10.1007/978-3-319-53733-7_5.
PDF pp. 6–8 (one-based), Algorithms 1–2 and Theorems 3–6:
- Theorems 3–4 concern the correctness and very weak FCP/FKP of a
  stabilized output, while Theorems 5–6 give learning-success guarantees
  under the target's very weak k-property and RHS rank bound r.
- Paper 09 fact:ky(b) cites these; prop:learners is its typed extension.
- Internal run soundness: dual_run_sound and primal_run_sound.
  These use semantic observations, sample exhaustion, reset coverage and
  rule/initial-label stabilization. The exact source conventions and
  identification-success direction must be distinguished from these results.
- No external theorem has been declared as a Lean axiom.

## Kanazawa (WoLLIC 2023)
Author copy: https://makotokanazawa.ws.hosei.ac.jp/publications/wollic2023.pdf
DOI: 10.1007/978-3-031-39784-4_1.
PDF pp. 11–15 (one-based), section 3.2, Algorithm 3, Theorems 7–8:
- Intersection is required among Gamma. Guarded expressions follow the
  left operand of intersection and both operands of union. Operation-symbol
  count, rank and terminal-block length are separate bounds.
- Q^{r,s} selects least representatives on the bounded concatenation test
  domain; E accumulates factors, J is retained until coverage fails.
  ExtendedExpressions, ExtendedQueryRepresentatives, ExtendedRun model
  these definitions; stage 0 in Lean corresponds to first positive stage.
- Theorem 7: correctness under stabilization, distinct from Theorem 8:
  convergence when the target has a bounded guarded-expression SPP
  (k chosen sufficiently large, with the distinguished start atom).
- extended_theorem8_hypotheses certifies the concrete H_n presentation.
  extended_finite_run_stabilizes alone proves only stabilization; it
  does not certify the correct language. Phase 89 introduces
  extended_run_stable_sound, extended_finite_stable_correct (requires
  coverage at a full-data reset), and extended_stage_covers_presentation
  (requires all mapped expressions selected). These passed independent CI #490, with standard axioms only, and were imported into the root audit in phase 91.
  Phase 90 adds extended_deleted_full_reset_coverage via global minimality
  and exact quotient tests, and extended_deleted_identifies for the finite
  family M_n. Phase 91 additionally packages both finite-family identification and the necessary exponential additional datum in extended_short_start_identifies_long_additional. Both focused audits and the full build succeeded in CI #505 (46570594928, 5637099). Phase 92 imports both focused audit modules into the root Paper09.Audit; this new integration is pending its own CI. General infinite-target
  Theorem 8 remains external. The parameter k is explained immediately
  before Theorem 8 (PDF page 13), rather than explicitly in its statement.
- PDF p. 15, property (d dagger prime): an initial D of polynomial cardinality,
  then a bounded-cardinality D', a single t, and a bounded-cardinality D''
  in nested quantifiers; the bounds on additional sets depend on the
  total lengths of the prefix already read. It is not an assertion of
  a polynomial length for each example. extended_three_block_bound
  proves the obstruction assuming stabilization and no other sample data
  outside the three pools. The source cardinality guarantee itself is
  not proved by that implication. To use the source guarantee, choose
  the allowed stream without interspersed extra examples before the
  guaranteed stable output, and extend it to an exhaustive presentation.

This is a source/interface review, not a formal proof of the cited theorems.
The two papers' other quoted separation statements and all manuscript
hypotheses still require final review.
