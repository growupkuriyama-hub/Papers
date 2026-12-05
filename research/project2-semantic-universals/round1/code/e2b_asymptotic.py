"""E2b [EXPLORATORY, added after E2 showed H1 failing at n <= 40]:
how does Bayes accuracy behave as set sizes grow?  Scene prior: n uniform on [N, 2N], a uniform on 0..n.
Full (two-count) observer, Bayes-optimal.  Compared with the ratio-observer continuum limit."""
import json, sys
import numpy as np
from e2_weber import bayes_accuracy, continuum_error, boundary_law
from quantifiers import BOUNDARIES

def prior_range(N):
    ns = list(range(N, 2 * N + 1)); pts = []
    for n in ns:
        for a in range(n + 1):
            pts.append((a, n - a, 1.0 / (len(ns) * (n + 1))))
    return pts

if __name__ == "__main__":
    out = {}
    sg = 0.15
    for N in (10, 20, 50, 100, 200):
        pr = prior_range(N)
        for s_sub in (0, 4):
            for nm in ("even", "most", "center", "edge"):
                out[f"N={N}|s={s_sub}|{nm}"] = round(bayes_accuracy(nm, pr, sg, s_sub), 4)
                print(N, s_sub, nm, out[f"N={N}|s={s_sub}|{nm}"], flush=True)
    for nm in ("most", "center", "edge"):
        out[f"ratio-continuum|{nm}"] = round(1 - continuum_error(BOUNDARIES[nm], sg), 4)
        out[f"law|{nm}"] = round(1 - boundary_law(BOUNDARIES[nm], sg), 4)
    print({k: v for k, v in out.items() if k.startswith(("ratio", "law"))})
    json.dump(out, open(sys.argv[1], "w"), indent=1)
