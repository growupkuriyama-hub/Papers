"""Classify all labeled semigroups of order 2,3,4 (one associative binary f, all constants)."""
import sys, os, json, time, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classify import classify
from solvable import solvable
from semigroups import semigroups
def canon(t, n):
    best = None
    for p in itertools.permutations(range(n)):
        inv = [0] * n
        for i, x in enumerate(p): inv[x] = i
        u = tuple(tuple(p[t[inv[a]][inv[b]]] for b in range(n)) for a in range(n))
        if best is None or u < best: best = u
    return best
out = {}
for n in (2, 3, 4):
    t0 = time.time(); cnt = {}; reps = {}
    for t in semigroups(n):
        c = classify(t, n)[0]; s = solvable(t, n)
        k = c + ('/solv' if s else '/nonsolv'); cnt[k] = cnt.get(k, 0) + 1
        cf = canon(t, n)
        reps.setdefault(cf, k)
    out[n] = {'labeled': cnt, 'iso_classes': {}, 'P_reps': [r for r, k in reps.items() if k.startswith('P')], 'mixed': [r for r, k in reps.items() if k in ('P/nonsolv', 'E/solv', '?/solv', '?/nonsolv')]}
    for k in reps.values(): out[n]['iso_classes'][k] = out[n]['iso_classes'].get(k, 0) + 1
    print(n, cnt, out[n]['iso_classes'], '(%.0fs)' % (time.time() - t0), flush=True)
json.dump({str(k): v for k, v in out.items()}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'semigroups.json'), 'w'))
