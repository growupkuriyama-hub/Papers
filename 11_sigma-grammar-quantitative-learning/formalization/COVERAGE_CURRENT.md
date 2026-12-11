# Current statement coverage: word-only manuscript

Baseline: [main b4dc9024](https://github.com/growupkuriyama-hub/Papers/commit/b4dc9024ba3b8c1998ec2101995473e1b417f53a),
which contains the bilingual notation revision from PR #331. The
[recursive source inventory](checkpoints/word-only-sources-2026-12-11.txt)
pins the active English TeX, not the PDF or the archived tree manuscript.

**3 of 12 proof-bearing numbered results** are checked on the stated
manuscript interfaces. Partial bridges, definitions, and the unnumbered
main-theorem summary are not counted. These numbers are not comparable
to the [earlier 9/24 checklist](https://github.com/growupkuriyama-hub/Papers/blob/b4dc9024ba3b8c1998ec2101995473e1b417f53a/11_sigma-grammar-quantitative-learning/formalization/COVERAGE_CURRENT.md):
the active word learner and CFG interface differ, and Result C is
archived. Its Lean modules remain buildable.

| Result | Manuscript label | Status |
|---|---|---|
| Proposition 3.2 | `prop:sound` | PARTIAL: the general reconstruction quotient is checked; the current direct word-factor CFG is not connected. |
| Theorem 3.3 | `thm:charsample` | PARTIAL: earlier characteristic-sample construction and bounds are checked in the general signature model; the exact word reconstruction still needs its bridge. |
| Proposition 3.4 | `prop:text-learner` | PARTIAL: earlier convergence and finite-chart interfaces are checked; the direct word operator, exact cheapest-repeat bound and full update-time statement are not certified together. |
| Lemma 3.5 | `lem:output-fibre` | PARTIAL: the two evidence exclusions are checked for the general filtered class; connect the current word CFG filtering and substitutability to that theorem. |
| Lemma 4.1 | `lem:word` | NOT CHECKED |
| Theorem 4.2 (A) | `thm:fibre-lower` | NOT CHECKED: fixed-vocabulary synchronization and the required-word construction. |
| Theorem 5.1 (B) | `thm:fibre-upper` | PARTIAL: the (F) side now has an unconditional polynomial all-type representative bound on reduced positive binary CFGs. Arbitrary nullable CFG normalization, the end-to-end positive-evidence bound, and the A-dependent necessity are not covered. |
| Lemma 5.2 | `lem:fibre-sentinels` | CHECKED: `P11.FixedTyping.BinaryCFG.many_sentinels`. |
| Corollary 5.3 | `cor:fibre-isolated` | CHECKED: `P11.FixedTyping.BinaryCFG.isolated_representative`. |
| Proposition 5.4 | `prop:minimum-reduction` | CHECKED: `BinaryCFG.LiteralExtension.minimum_reduction`; an intrinsic equivalent proof uses finite ideal stability instead of Rees coordinates. |
| Corollary 5.5 | `cor:tcs1-operator` | NOT CHECKED: the optional arXiv-v5 companion transfer. |
| Proposition 5.6 | `prop:fibre-test` | NOT CHECKED: finite corner and fibre ingredients are available; the automaton algorithm and its complexity are not. |

## What changed in the word-only rebase

`P11.FixedTyping.AlignedBlocks.all_type_representatives_of_bad_fibres`
now starts from exactly the bad-idempotent fibre condition, internally
chooses the minimal ideal, a positive exponent and an aligned block width,
and bounds a representative at every realized typed label of a reduced
positive binary CFG. The representative has the original type and the
same full distribution. Parameters for the bound are chosen before the
grammar. `polynomial_representatives_of_bad_fibres` also verifies
a bound of the form `c * (N + T + 1)^d` with `c,d` independent
of the grammar; it does not certify the sharper degree in the text. This removes the former bounded-forest-prefix premise; it does
not formalize the full factorization-forest theorem cited in the paper.

See the [run-cover proof and validation checkpoint](checkpoints/outside-run-cover-2026-12-11.md)
for the argument, quantitative interface, and the next handoff.
