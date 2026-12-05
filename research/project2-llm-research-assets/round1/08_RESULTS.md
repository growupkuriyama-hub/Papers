# 08 — Results (all conditions, including negative results)

Artificial data only (X_{2,4}, 5-word training sets; group-product pilot). Nothing here is a claim about large pretrained LLMs.

## R1. Non-neural, exact (route A) — see 05 for statements
| Comparison on the 312 (shape × order) cases | Result | File |
|---|---|---|
| 06 LReach reproduced from ancillary script | rows 9/12 fail in all orders; rows 10/13 fail exactly in the 8 D4 orders (12 words); others 16 | `a0_ngram_vs_laminar.json` |
| Chang Cover_1 (positive transport) | = full cube in all 312 ⇒ all 2672 unimodular samples; LReach ⊆ Cover_1 always; differ exactly on the 576 nonlocking samples | `a1_chang_coverage.json` |
| Interval-restricted Cover^{(2)}_1 | ⊇ LReach in all; equal in 250, strict in 62 | `a2_interval_coverage.json` |
| Cyclic bigram support Bi | Bi = LReach in 8 (row 13 D4); Bi ⊆ LReach in 280; Horn-violating words of rows 10/13 excluded by Bi in all D4 orders | `a0`, `a4_witness_paths.txt` |
| Baseline predictions of the crossing contrast D (rows 10 / 13) | bigram α=.1: −3.75 / −1.37; trigram: −0.46 / +0.17; unigram 0; Chang 0 | `a3_baseline_predictions.json` |

## R2. POS neural experiment (pre-registered, `06_PREREG.md` @ 97cc261)
2160 runs: tf 720, gru 720, tfw2 720 (480 critical rows + 240 control rows). Total CPU time ≈ 883 s (tf) + 625 s (gru) + 690 s (tfw2). **No non-converged run at step 300** (all train loss ≈ 0.183–0.192 vs optimum 0.179).

### R2.1 Primary H_A (rows 9,10,12,13; 11 unseen valid words per run; 20 (row,seed) clusters; full-string log-prob; checkpoint 300)
| arch | β_reach (nats) | 95% cluster-bootstrap CI | R² bigram only | R² bigram+reach | prereg verdict |
|---|---:|---|---:|---:|---|
| **tf (primary)** | **2.84** | **[1.93, 3.58]** | 0.724 | 0.743 | **supported** |
| gru | 3.34 | [2.56, 3.86] | 0.655 | 0.689 | supported (secondary) |
| tfw2 | 7.22 | [5.44, 8.56] | 0.383 | 0.463 | supported (secondary) |
Checkpoint 100: tf 2.27 [1.56, 2.85], gru 1.81 [1.33, 2.19], tfw2 5.44 [4.00, 6.50].

### R2.2 S1 crossing contrast D (rows 10, 13; 10 (row,seed) units)
| arch | mean D | 95% CI | D row 10 | D row 13 | units with D<0 |
|---|---:|---|---:|---:|---:|
| tf | −1.45 | [−3.66, 0.71] | −4.82 | **+1.92** | 5/10 |
| gru | −1.36 | [−1.87, −0.83] | −2.11 | −0.61 | 10/10 |
| tfw2 | −1.82 | [−3.52, −0.11] | −4.41 | +0.77 | 6/10 |
For the Transformer the crossing contrast is **not significant and reverses sign on K13**, the shape where the bigram support coincides exactly with 06's reach.

### R2.3 S3 discriminating classes (mean run-centred log-prob, tf ckpt 300)
(a) 06-reach ∧ Bi-excluded −2.28 (n=1800); (b) 06-unreach ∧ Bi-excluded −7.19 (n=1160); (c) 06-unreach ∧ Bi-admitted +2.32 (n=280); (d) 06-reach ∧ Bi-admitted +5.78 (n=2040). Ordering a>b and d>c as 06 predicts; same ordering for gru and tfw2 except tfw2 c (−4.64) < a (−0.55).

### R2.4 S4 sanity
| arch | seen | unseen valid | invalid (mean) | B-half lp of unseen valid | unseen B-half with p>0.5 |
|---|---:|---:|---:|---:|---:|
| tf | −1.65 | −16.80 | −21.94 | −5.72 | 26.2% |
| gru | −1.73 | −15.90 | **−15.54** | −6.96 | 0.8% |
| tfw2 | −1.65 | −28.44 | **−22.81** | −17.34 | 0.0% |
Only the global Transformer ranks unseen valid words above slot-mismatched invalid words on average and partially generalizes the A→B copy. **GRU and window-2 attention never learned the copy relation for unseen prefixes** (window 2 cannot reach a_j from b_j, distance 4). Their full-string "06 effects" therefore are not effects on slot-consistent language generalization.

## R3. Exploratory (post hoc; NOT pre-registered) — robustness
- Adding trigram lp, min Hamming distance to K, #distance-1 neighbours, AR deviation depth: pooled tf β_reach = 2.80 [2.03, 3.47]; gru 3.41; tfw2 7.02 (`pos_exploratory.json`).
- **Within-shape design (rows 10/13 only: the abstract sample is fixed and only slot order changes reachability):** full-string tf β_reach with bigram control 0.24 [−0.31, 0.75]; with all controls 1.07 [0.26, 1.75] but R² gain 0.806→0.807.
- **A-half only (combination generalization before copying), bigram-of-A-half control** (`pos_ahalf_exploratory.json`):
| arch | pooled β | within-shape β |
|---|---|---|
| tf | 1.49 [1.01, 1.82] | **−0.05 [−0.22, 0.12]** |
| gru | 1.65 [1.36, 1.83] | 0.67 [0.52, 0.82] |
| tfw2 | 1.61 [1.13, 1.93] | 0.08 [−0.00, 0.16] |
- Adding all-pairs value-pattern coverage (pairmiss, an order-free tuple-coverage measure) to the A-half model: tf β_reach 1.10 [0.57, 1.53]; gru 1.23 [0.89, 1.49]; tfw2 1.20 [0.66, 1.64] (`pos_paircov_exploratory.json`).

**Reading.** In these rows every unseen word is Chang-covered (R1), so 06-unreachable words are exactly "path-only" items. Across shapes (pooled), path-only items get lower A-half probability than laminar-reachable items even after bigram and pairwise-coverage controls. But **the slot-order manipulation that is 06's signature has no effect on the global Transformer's A-half generalization**; where an order effect appears in full strings, it is explained by the cyclic adjacency (junction) and the failure to copy.

## R4. FUNC pilot (route A, second protocol)
Memorization regime in all three pilots (test accuracy ≤ chance in every coverage class). Confirmatory run not executed; see `07_EXPERIMENTS.md`.

## R5. Route C
No experiment executed.

## Corrections log
- `a3` first version assumed paper coordinate x_i = bit i; assertion failed; corrected to x_i = bit (3−i) by matching reach sets before any neural run (commit ab66a12→97cc261 history).
- 05 Prop A.5 first draft said "Bi ⊆ LReach in 296/312"; recomputed 280/312 before commit 97cc261.
- `analyze_pos.py` S1 divided by zero on partial data (no results affected).
