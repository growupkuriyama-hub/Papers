# code/ — Round 2 "One Rule Apart"

Python 3 (tested 3.13.18), standard library only. Run from `round2-one-rule-apart/`. Deterministic except the
family bootstrap in `r2_dryer_models.py` (seed 20261204). Output checksums: `out/SHA256SUMS.txt` (verified identical
after a full re-run on 2026-12-05).

| Script | Command | Output | What |
|---|---|---|---|
| r2_a1_cost.py | `python3 code/r2_a1_cost.py 8 10` | out/r2_a1_cost.json | c(π): interval DP / decomposition-tree formula / brute force; all perms n≤8, separable n≤10 |
| r2_processors.py | `python3 code/r2_processors.py 7` | out/r2_processors.json | stack machines M0, M1, M2a, M2a_len, M2b, M2c vs c, all perms n≤7 |
| r2_processors_contig.py | `python3 code/r2_processors_contig.py` | out/r2_processors_contig.json | M2d, M2e (input-contiguous blocks) — added after r2_processors |
| r2_production_stack.py | `python3 code/r2_production_stack.py` | stdout | stack-producible orders (top-down / bottom-up planning) |
| r2_n1_trees.py | `python3 code/r2_n1_trees.py 4 4` | out/r2_n1_trees.json | selection spine Σ_m: generation (indexed atoms) and CKY + semantic check (unindexed atoms) |
| r2_n1_m5_and_fin.py | `python3 code/r2_n1_m5_and_fin.py` | out/r2_n1_m5_and_fin.json | m=5 (generation only); finite lexicon G_fin cross-serial check m≤6 |
| r2_a2_classes.py | `python3 code/r2_a2_classes.py 10` | out/r2_a2_classes.json | generating function vs enumeration, hereditary test of C_k |
| r2_ud_clusters.py | `python3 -I code/r2_ud_clusters.py <dir with UD_* clones>` | out/r2_ud_clusters.json | PREREG three-verb-cluster test |
| r2_dryer_models.py | `python3 -I code/r2_dryer_models.py <dryerorder/cldf>` | out/r2_dryer_models.json | Dryer recount, LOFO log scores, family bootstrap (exploratory) |

## Data (not redistributed; only aggregates stored)
- Dryer 2018: `git clone https://github.com/cldf-datasets/dryerorder && git -C dryerorder checkout 9f6b663745555e343239935543387c9f81328890` (CC-BY-4.0).
- UD treebanks (GitHub UniversalDependencies, shallow clones at): UD_German-GSD f223fbc, UD_German-HDT 8c45e44, UD_German-PUD d9c3dfb,
  UD_Dutch-Alpino cc9c460, UD_Dutch-LassySmall 75b44e6, UD_Afrikaans-AfriBooms ba0bd43 (CC BY-SA 4.0; PUD CC BY-SA 3.0).
