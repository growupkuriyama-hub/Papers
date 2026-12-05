# Code — Project #2 Semantic Universals Round 1

Requirements: Python ≥ 3.11, numpy, scipy (tested: Python 3.13.18, numpy 2.5.3, scipy 1.18.1). No network access needed; no external data.

| Script | Experiment (09) | Output | Runtime (2 CPUs) |
|---|---|---|---|
| quantifiers.py | definitions (CQE layer) | — | — |
| e1_e3_e4.py | E1 row counts, E3 extrapolation horizon, E4 tell-tales | results/e1_e3_e4.json | ~1 s |
| e2_weber.py | E2 Weber Bayes accuracy + H2 continuum check | results/e2_results.json | ~30 s |
| e2b_asymptotic.py | E2b [exploratory] growing set sizes | results/e2b_asymptotic.json | ~15 s |
| e2c_alt.py | E2c [exploratory] monotone non-robust Q_alt | results/e2c_alt.json | ~20 s |
| e5_converse.py | E5 converse symmetry (arg 2 = N_MC, used 2000) | results/e5_converse.json | ~1 min |
| e6_mdl.py | E6 DSL minimal description length | results/e6_mdl.json | ~20 min |
| rerun_all.sh | re-runs everything into results_rerun/ and byte-compares | results_rerun_log.txt | ~25 min |

Run from this directory: `python3 e2_weber.py ../results/e2_results.json` etc., or `./rerun_all.sh`.

## Restoring the work from the bundle
The bundle is **incremental**: it requires commit 04b687c40cabd6afaed7520426af65a8aa0ff37d (origin/main at the start of this round).
```
git clone https://github.com/growupkuriyama-hub/Papers restored   # or any clone containing 04b687c
cd restored
git bundle verify ../project2_semantic_universals_round1.bundle
git fetch ../project2_semantic_universals_round1.bundle project2/semantic-universals-research:project2/semantic-universals-research
git checkout project2/semantic-universals-research
cd research/project2-semantic-universals/round1/code && ./rerun_all.sh
```
Without network access, the folder `research/project2-semantic-universals/round1/` inside the ZIP is self-contained (documents, code, results).
