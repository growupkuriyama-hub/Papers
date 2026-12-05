# 06 — Pre-registration (POS experiment, route A)

**Fixed and committed before any confirmatory run.** Commit SHA of this file is recorded in `00_PROGRESS.md`.

## Pilot disclosure
`pilot/timing_{tf,tfw2,gru}.jsonl`: one seed, row 10, orders 0123 and 0132, 300 steps, run only to measure wall time (≈1 s/run). The printed per-word log-probs were seen but not analyzed; no setting was changed after seeing them. Pilot runs are excluded from all analyses.

## Design
- Code: `code/pos_lm.py` (this commit). Data: K^π for rows {1, 8, 9, 10, 12, 13} of 06 `thm:rank4-complete-census` (rows 1, 8 = all-lock controls; 9, 12 = all-order failures; 10, 13 = D4 mixed), all 24 slot orders, seeds 0–4.
- Architectures: `tf` (primary; 2 layers, d=64, 4 heads, FF 256, pre-LN, learned absolute positions, global causal attention, 103,058 params), `gru` (1 layer, d=64, 27,282 params), `tfw2` (as tf, causal window = 2 previous tokens).
- Training: AdamW lr 1e-3, weight decay 0.01, full batch of the 5 words, 300 steps, no dropout, no early stopping. Checkpoints 100 (secondary) and 300 (primary). Same recipe for every condition; nothing tuned.
- Scoring: full-string log-prob (9 predicted tokens incl. EOS) of all 16 valid words; A-half and B-half parts; mean and max over 240 invalid (A/B-mismatched) words.
- Unit structure: run = (arch, row, order, seed). Orders are not independent tasks (D4/S4 related); **inference clusters on (row, seed)**.

## Predictors (all computed before neural runs; `results/a3_baseline_predictions.json`, `a0`, `a1`)
- reach06(w) ∈ {0,1}: w ∈ LReach(K^π).
- lp_bi(w): add-0.1 smoothed bigram LM log-prob on the 10-token word (fit on K^π).
- Chang Cover_1 = full cube everywhere ⇒ constant (no prediction).

## Hypotheses and predictions
- **H_A (06 transfer), primary.** Arch `tf`, checkpoint 300, rows {9,10,12,13}, items = 11 unseen valid words per run. Within each run center the neural log-prob y and lp_bi (subtract the run mean over its 11 items); standardize centered lp_bi over the pooled data. OLS y_c ~ β_reach·reach06_c + β_bi·lp_bi_c (reach06 also run-centered). **Prediction: β_reach > 0.** Inference: cluster bootstrap over the 20 (row, seed) clusters, 4000 resamples, percentile 95% CI. Supported iff CI lower bound > 0.
- Competing predictions: bigram-only ⇒ β_reach = 0; Chang coverage ⇒ no reach effect and no order effect; unigram ⇒ no order effect.
- **S1.** Rows 10, 13: Δ(run) = mean y over the 4 Horn-violating unseen words − mean y over the other 7 unseen; D = mean_{D4 orders} Δ − mean_{non-D4 orders} Δ per (row, seed). Baseline predictions of D (`a3`): bigram(α=0.1) −3.75 / −1.37, trigram −0.46 / +0.17, unigram 0, laminar indicator −1. Report mean D with bootstrap CI over the 10 (row, seed) units. **Not discriminating between 06 and bigram by itself** (05 Prop A.5).
- **S2.** H_A regression repeated for `gru`, `tfw2`, and checkpoint 100.
- **S3. Discriminating items.** In rows 9,10,12,13, classify unseen words: (a) 06-reach ∧ Bi-excluded, (b) 06-unreach ∧ Bi-excluded, (c) 06-unreach ∧ Bi-admitted (row 9/12 only), (d) 06-reach ∧ Bi-admitted. Report mean centered y per class. 06 predicts (a) > (b) and (d) > (c); bigram support predicts (a) ≈ (b) and (c) ≈ (d) beyond graded lp_bi.
- **S4. Sanity.** Invalid mean lp < unseen valid mean lp; B-half lp of unseen valid words (copy generalization); training loss.

## Exclusions and failures
No run is excluded. A run with training loss > 0.25 at step 300 is counted and reported as non-converged (the empirical optimum is ln 5/9 ≈ 0.179 per token).

## Budget
6 rows × 24 orders × 5 seeds × 3 archs = 2160 runs, ≈ 1 s each, 2 processes in parallel. Hard cap 90 min wall; if exceeded, `tfw2` is dropped first and reported as not executed.

## Interpretation rules (fixed)
- β_reach > 0 (CI excludes 0): the 06 laminar reach carries information about the Transformer's inductive bias beyond the adjacent-pair statistic, within this POS setting only. This would be `[EXPERIMENT ONLY]` support, not a mechanism.
- CI includes 0 or β_reach < 0: H_A not supported; the 06 order effect, if present in S1, is attributed to adjacent-pair statistics. This would falsify the *transfer hypothesis*, not 06's theorems.
- Nothing here licenses claims about large LLMs.
