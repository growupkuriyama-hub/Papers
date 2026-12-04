# Round 4 code

| file | purpose | run | output |
|---|---|---|---|
| corpus_r4.py | pre-committed corpus definitions (v1, commit 9c802ed) + exploratory v2 (MMPOST/MMPRE) | `python3 corpus_r4.py <silver_dir>` | corpus_r4_output.txt |
| sample_extra.py | exploratory precision sample of DECL_CX_NOAUX (seed 20261205) | `python3 sample_extra.py <silver_dir>` | sample_extra_output.txt |
| manual_audit_r4.md | single-AI-rater judgments of the printed samples | — | — |
| corrected_rates.py | precision-corrected rates, rho, kappa, lambda, Poisson test | `python3 corrected_rates.py` | corrected_rates_output.txt |
| theoremR_corpus.py | Theorem R split gain vs BIC cost on corrected counts | `python3 theoremR_corpus.py` | theoremR_corpus_output.txt |
| pfm_experiment.py | PFM learner on synthetic O0 strings, conditions C0–C7, threshold v1/v2 | `python3 pfm_experiment.py` | pfm_experiment_output.txt |

Dependencies: Python 3 standard library only. corpus_r4.py imports Round 3's `data_audit.py` (`../../round3-emergence/code`).
Data (not redistributed; CC BY-SA 4.0): xiulinyang UD-CHILDES silver `c313f5f` (`silver_data/silver/UD-CHILDES_silver/*.conllu`).
UD parses are used only for the researcher's counting; no learner sees them.
