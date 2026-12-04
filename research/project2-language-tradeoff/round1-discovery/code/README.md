# code/ — Project #2 trade-off Round 1

Python 3 (tested 3.13.18), standard library only. Run from `round1-discovery/`.

| Script | Command | Output | What |
|---|---|---|---|
| t0_oldC_recheck.py | `python3 code/t0_oldC_recheck.py` | stdout | old candidate C closed form vs exhaustive enumeration |
| a1_local_vs_global.py | `python3 code/a1_local_vs_global.py` (~10 min) | out/a1_local_vs_global.json | chi of chain conflict graphs, SL_w feasibility, all sequential transducers with |Q|<=2 (d<=10), stacking |
| e1_dom_price.py | `python3 code/e1_dom_price.py` | stdout | DOM price of locality (illustrative distributions) |
| p1_german_agreement_timing.py | `python3 -I code/p1_german_agreement_timing.py <UD_German-HDT> <UD_German-GSD>` | out/p1_UD_German-*.json | pre-registered test (12), bootstrap seed 20261205 |

Note: in a1_local_vs_global.json the field `global_opt` = ceil(log2 d) is the fixed-length optimum; the variable-length
optimum used in 05 is ceil(log2(d+1)) - 1.

Data (not redistributed; aggregates only): UD_German-HDT @ 8c45e44, UD_German-GSD @ f223fbc (GitHub UniversalDependencies,
CC BY-SA 4.0): `git clone --depth 1 https://github.com/UniversalDependencies/UD_German-HDT`.
