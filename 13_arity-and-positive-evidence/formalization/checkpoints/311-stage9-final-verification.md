# CP311 — Final Lean verification of the Stage 9 bilingual manuscript

## Frozen inputs

- English/Japanese TeX commit: `88ce714dc36650065b0665411e31169c2d2b0f49`.
- English/Japanese PDFs: `75ac695eb24b96661fb637d6234b44805dc51871`.
- Package build and full audit source: `29d884cc16303f8214b7be4fa0dd004a210ed62c` (#812).
- `4b2b8855e1aa5d5b8530f22cd75118af1d26bb5f` (#813) adds
  documentation and the two targeted verification entry points only.
- Independently compared Git object IDs for 18 active TeX files and
  two active PDFs to their respective frozen revisions. All match.

## Coverage

All 37 current numbered mathematical statements match checked Lean
statements or proof compositions. The other seven numbered entries
(three definitions and four examples) are mapped separately.
[COVERAGE_STAGE9.md](../COVERAGE_STAGE9.md) is the bilingual source
crosswalk. The executable roster check is deliberately only an
inventory check; correspondence of hypotheses, conclusions and
measures is recorded separately in the crosswalk.

The substantive replacements verified here are the intrinsic
three-block and directed pair-graph test (2.9–2.10), the shorter
image floor and exact shortest-subtree premise (5.4–5.6), and the
unified ordinary/enlarged-data learner with and without a fixed cap
(7.7–7.9). The fixed-cap proof uses the actual same-cap compiler and
actual metered operator, not a larger cap or an unmetered substitute.
The Boolean-emptiness statement uses the checked effective automata
and Parikh route described in the crosswalk. No removed appendix or
former Section 9 result is counted as an active statement.

## Verification result

- Lean 4.19.0: successful `lake build P13` with warnings treated as errors.
- All 292 regression files at #812 plus the Stage 9 focused import
  audit at #813 passed. No warnings, errors or `sorryAx`.
- All 2,571 historical audit commands and 15 targeted Stage 9 named axiom
  checks passed. These are checks, not a claim of 2,586 distinct theorems.
- All 211 immutable migrated-source SHA-256 checks passed.
- Reproducible imports and work bounds use the verification package's
  fixed-typing list-cell/indexed graph models, not wall-clock timing.

Paper 13's requested Stage 9 verification is complete. This is not a
claim of peer review or submission readiness. No manuscript, PDF,
Paper 11 or KTI content was changed for this validation.

Reproduction from the formalization directory: `./check.sh`, then
`python3 -IWerror tests/check_stage9_roster.py` and
`sha256sum -c snapshots/paper11.sha256`.
