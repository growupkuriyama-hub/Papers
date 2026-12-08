"""Completely simple semigroups M[G; I, Lambda; P] (Rees matrix, G cyclic Z_m) as observers with
all constants: classify (conjunctive context or polynomial certificate)."""
import sys, os, json, itertools, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
from classify import classify, conj_certificate
def rees(m, I, L, P):
    els = [(i, g, l) for i in range(I) for g in range(m) for l in range(L)]
    ix = {e: k for k, e in enumerate(els)}
    tab = tuple(tuple(ix[(a[0], (a[1] + P[a[2]][b[0]] + b[1]) % m, b[2])] for b in els) for a in els)
    return tab, len(els)
cases = [tuple(json.loads(sys.argv[1]))]
res = []
for m, I, L, P in cases:
    tab, n = rees(m, I, L, P); t0 = time.time()
    c = conj_certificate([list(r) for r in tab], n)
    out = ('E', str(c)[:200]) if c else classify(tab, n)[:1]
    print('Z%d I=%d L=%d P=%s n=%d:' % (m, I, L, P, n), out, '(%.0fs)' % (time.time() - t0), flush=True)
    res.append([m, I, L, P, n, str(out)[:300]])
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'rees_%s.json' % sys.argv[2]), 'w'))
