# Round 5 code

Python 3 standard library + sympy 1.14.0 (`pip install sympy`). Run with `PYTHONDONTWRITEBYTECODE=1` from this directory.

| script | purpose | pre-committed? | output |
|---|---|---|---|
| r4_regression.py | Round 4 U2 counterexample, Theorem R examples, Beta/NML checks | — (regression test) | r4_regression_output.txt |
| agreement_rivals.py | rival agreement rules on example sentences | — | agreement_rivals_output.txt |
| grammar.py | world A+ generator, evaluator recognisers, H/L question builders | spec 22580c9 | — |
| expA_invariants.py | exact invariant space (T1/T2/T3), integer candidates, principles S1–S4 | yes (22580c9) | expA_invariants_output.txt |
| expA2_selection.py | lexicon scaling and S5 | **exploratory** | expA2_selection_output.txt |
| expX_xhat.py | X-hat = 2-local ∩ counter vs L(NP) | yes | expX_xhat_output.txt |
| expX_vp.py | predicate class: 2-local, 3-local, two typed counters | **exploratory** | expX_vp_output.txt |
| expB_generalization.py | learner A*, conditions C0–C7 | yes | expB_generalization_output.txt |
| corpus_r5.py | clause counter on adult declaratives (silver) | yes (ef5184b) | corpus_r5_output.txt |
| corpus_r5_baseline.py | FIRST-finite baseline, fragment count | **exploratory** | corpus_r5_baseline_output.txt |

Corpus scripts take the silver directory as argument (`.../UD-CHILDES_silver`) and import Round 3/4 code. Data are not redistributed (CC BY-SA 4.0).
UD parses are used only by the researcher (evaluation and the Level-0 role weights); no learner sees them.
