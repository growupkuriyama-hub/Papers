# code/ — Round 1 experiments

Python 3, standard library only. Deterministic. Run from `round1-discovery/`.

| Script | What | Command | Output |
|---|---|---|---|
| `e1_width.py` | width hierarchy wfree / wfix, counts, bases, closure, simple perms | `python3 code/e1_width.py 9` (~20 s) | `out/e1_width_n9.json` |
| `e2_ccg_fibres.py` | pure first-order CCG over a chain: gap-sign invariance, fibres, Shupamem test, rigid orders | `python3 code/e2_ccg_fibres.py` | `out/e2_ccg_fibres.json` |
| `e2b_rule_classes.py` | image of every rule set R ⊇ {>,<}, compared with classical classes (exploratory, added after E2) | `python3 code/e2b_rule_classes.py 7` | `out/e2b_rule_classes.json` |
| `e2c_check_av213.py` | verifies L_n({>,<,<B,>Bx}) = Av(213), L_n({>,<,>B,<Bx}) = Av(312) | `python3 code/e2c_check_av213.py 8` | stdout |
| `e3_dryer.py` | Dryer (2018) Table 1 vs classes | `python3 -I code/e3_dryer.py <dryerorder/cldf>` | `out/e3_dryer.json` |
| `e4_case_order.py` | candidate C toy model | `python3 code/e4_case_order.py` | stdout |
| `e5_min_bx.py` | min #<Bx per separable order (exploratory) | `python3 code/e5_min_bx.py` | `out/e5_min_bx.json` |
| `e6_tiers.py` | rule tiers vs Dryer counts (exploratory, post hoc) | `python3 -I code/e6_tiers.py <dryerorder/cldf>` | `out/e6_tiers.json` |

## Data
Dryer (2018) via `https://github.com/cldf-datasets/dryerorder` at commit `9f6b663745555e343239935543387c9f81328890` (CC-BY-4.0;
cite Dryer, M. S. 2018, On the order of demonstrative, numeral, adjective, and noun, Language 94(4):798–833).
The dataset itself is **not** redistributed here; only aggregate counts (and, for the five Num-N-Dem-A languages, names and
Dryer's own codings) are stored in `out/`. To reproduce: `git clone https://github.com/cldf-datasets/dryerorder && git -C dryerorder checkout 9f6b663`.

Shupamem orders (Nchare 2012) and Cinque's 14 are taken from Steedman (2020) as reported there (letters a–x), hard-coded in the scripts.
