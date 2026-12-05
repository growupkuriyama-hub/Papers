# 07 — Experiments (conditions, commands, data)

## Environment (measured)
CPU only (Intel Xeon, 2 vCPU, 7 GiB RAM, no GPU). Python 3.13.18; PyTorch 2.15.0 (PyPI wheel, CUDA build run on CPU; the CPU-only index `download.pytorch.org` was blocked by the session proxy — 403 — and was not circumvented); numpy 2.5.3. `torch.set_num_threads(1)`, two processes in parallel. PyTorch CPU kernels are not guaranteed bit-reproducible across machines; seeds fix data order and initialization.

## E-POS (route A, confirmatory; prereg `06_PREREG.md`, commit 97cc261)
- Code: `code/pos_lm.py`; analysis `code/analyze_pos.py`; non-neural predictors `code/a0_ngram_vs_laminar.py`, `a1_chang_coverage.py`, `a3_baseline_predictions.py`.
- Commands (exactly as run):
  ```
  python3 pos_lm.py --arch tf   --rows 1,8,9,10,12,13 --seeds 0-4 --steps 300 --ckpts 100,300 --out ../results/raw/pos_tf.jsonl
  python3 pos_lm.py --arch tfw2 --rows 9,10,12,13      --seeds 0-4 --steps 300 --ckpts 100,300 --out ../results/raw/pos_tfw2.jsonl
  python3 pos_lm.py --arch gru  --rows 1,8,9,10,12,13 --seeds 0-4 --steps 300 --ckpts 100,300 --out ../results/raw/pos_gru.jsonl
  python3 pos_lm.py --arch tfw2 --rows 1,8             --seeds 0-4 --steps 300 --ckpts 100,300 --out ../results/raw/pos_tfw2_ctrl.jsonl
  python3 analyze_pos.py
  ```
- Data: 5 training words per run (06 shapes, all 24 slot orders); unique examples 5, 300 full-batch updates (1500 example presentations). Train/test: train = K^π, test = the 11 unseen valid words (scored) + 240 invalid words (scored); no validation set is used for any decision (fixed step count).
- Leakage check: by construction test words are exactly the cube vectors not in K^π (asserted in `a3`).
- Counterbalancing: letters are position-specific and embeddings randomly initialized per seed, so no token ID carries an index meaning across positions; bit-flip symmetry is not separately counterbalanced (06 bit flips are learner symmetries; for neural nets they are relabelings of randomly initialized embeddings).

## E-FUNC (route A, second protocol) — pilot only, confirmatory run NOT EXECUTED
- Code: `code/func_overlap_data.py` (exact Chang coverage on group-product data with index sets {1,2},{2,3}; secondary all proper I), `code/func_train.py`.
- Purpose: test path-only (alternating overlap chain) items vs laminar-covered items with real training sets.
- Pilot (`pilot/func_pilot.jsonl`, seed 99, 2-layer TF d=128, AdamW lr 1e-3 wd 0.1, batch 256, 3000 steps):

| group | train | test acc | acc L | acc P | acc U | chance |
|---|---:|---:|---:|---:|---:|---:|
| A5, 2% | 4320 | 0.011 | 0.015 (n=48,595) | 0.009 (109,576) | 0.012 (53,509) | 0.017 |
| S4, 10% | 1382 | 0.014 | 0.014 (11,892) | 0.008 (376) | 0.011 (174) | 0.042 |
| S4, 8% | 1105 | 0.017 | 0.018 (10,597) | 0.006 (1,627) | 0.038 (495) | 0.042 |

  Train accuracy 1.0 in all three: pure memorization; no class generalizes above chance, so the L/P/U contrast is undefined at this scale. **Decision (made from the pilot, disclosed):** no confirmatory FUNC run in this round. Under Chang's own scaling (N ≳ n^{2.26} for 2-hop with large models and long training) the informative regime needs larger data/longer training than the CPU budget allows. Class sizes vs density are in the `func_overlap_data.py` printout (e.g. A5 2%: L 48,005 / P 110,981 / U 52,694 restricted).
