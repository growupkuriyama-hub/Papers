# 00_PROGRESS — Project #2 RESET / Semantic Universals Round 1

- Start: 2026-12-05 13:45 JST (Asia/Tokyo)
- Repository: growupkuriyama-hub/Papers (clone URL resolves to growupkuriyama-hub/papers)
- origin/main actual SHA at start (via `git ls-remote origin`): `04b687c40cabd6afaed7520426af65a8aa0ff37d`
  (coincides with the earlier base; verified, not assumed)
- Pre-existing branch `project2/semantic-universals-research`: NONE on origin at start (ls-remote checked).
  Created fresh from verified main.
- Other project2 branches seen (read-only, not modified): claude-strategy-review, hierarchical-observation-research,
  language-tradeoff-research, possible-human-grammars-research, poverty-of-stimulus-research.
- Write access: push of the start commit succeeded; verified with `git ls-remote` (18e2866…).

## Stage log
| Stage | Status | Notes |
|---|---|---|
| 0 history/permissions | done | branch created from verified main, push verified |
| 1 literature | done (round-1 depth) | 02, 03; 2026 Cognition paper READ-AUTO 2×; OSF raw data UNAVAILABLE (network) |
| 2 definitions + pre-registered enumeration | done | 01, 03, 09 committed (48243b2) before any experiment code |
| 3 routes A–E | done | 04 (A), 05 (B), 06 (C), 07 (D/Weber, main), E not attempted (12) |
| 4 verification | done | numerical checks of W1–W3, E3/E4 brute force; full rerun byte-identical (results_rerun_log.txt) |
| 5 adversarial review / decision / save | done | 13 (self-review, not independent), 14 **NO-GO**, 15 freeze |

## Final record
- Decision: **NO-GO** (flagship); scores (i) 45 / (ii) 63 / (iii) 40. Frozen with restart conditions (15).
- Full rerun of all code (rerun_all.sh): all six result files byte-identical to the first runs.
- Deviations from pre-registration: listed in 10 (H1 failed; H3 MDL clause failed; E4 harness fix; E5 tie bug fix, N_MC 2000; E6 pruning).
- External data: OSF gv25w [UNAVAILABLE] from the workspace (network); no data or PDFs stored.
- Deliverables: PROJECT2_SEMANTIC_UNIVERSALS_ROUND1_FULL.md (this folder); incremental bundle and ZIP are produced after the final commit — their verify/list-heads output and SHA are recorded in RESTORE_README.txt inside the ZIP (a bundle cannot contain its own record).
