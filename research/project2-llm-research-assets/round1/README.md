# Project #2 — LLM track, Round 1: algebra and geometry of compositional generalization

**Verdict:** CONDITIONAL GO for route A only (実績 40 / 潜在 63 / 継続 48). See `13_FINAL_VERDICT.md`.

## Reading order
1. `13_FINAL_VERDICT.md` — verdict, scores, answer to the closing question
2. `05_PROOFS_AND_COUNTEREXAMPLES.md` — Thm A.1 (06 reach ⊆ Chang coverage), census comparison, overlap-chain witness, bigram counterexample
3. `08_RESULTS.md` — all numbers (pre-registered and exploratory, clearly separated)
4. `09_ADVERSARIAL_REVIEW.md`, `10_TRANSFER_AND_DESIGN.md`, `14_NEXT_PROMPT_OR_FREEZE.md`
5. Audits: `01_ASSET_AUDIT.md`, `02_LITERATURE_AUDIT.md`, `03_ROUTE_COMPARISON.md`; models `04_FORMAL_MODELS.md`; prereg `06_PREREG.md`; runs `07_EXPERIMENTS.md`
6. `PROJECT2_LLM_RESEARCH_ASSETS_ROUND1_FULL.md` — all of the above concatenated

## Reproduce (CPU, Python 3.13, numpy, torch ≥ 2.x)
```
cd code
python3 ofet_audit_v32.py                 # 06 ancillary census (unchanged copy)
python3 a0_ngram_vs_laminar.py            # n-gram supports vs 06 reach        -> results/a0_*.json
python3 a1_chang_coverage.py              # Chang coverage (positive transport) -> results/a1_*.json
python3 a2_interval_coverage.py           # interval-restricted coverage        -> results/a2_*.json
python3 a3_baseline_predictions.py        # prereg baseline predictions         -> results/a3_*.json
python3 a4_witness_paths.py               # explicit overlap-chain witness
# POS experiment (~40 min wall on 2 cores): see 07_EXPERIMENTS.md for the exact four commands
python3 analyze_pos.py                    # pre-registered analysis -> results/pos_analysis.json
python3 analyze_pos_exploratory.py; python3 analyze_pos_ahalf.py; python3 analyze_pos_paircov.py   # exploratory
python3 func_overlap_data.py              # FUNC class sizes; func_train.py for the pilot
```
Raw per-run outputs: `results/raw/*.jsonl` (JSON lines; no model weights stored). Pilot runs: `pilot/`.
