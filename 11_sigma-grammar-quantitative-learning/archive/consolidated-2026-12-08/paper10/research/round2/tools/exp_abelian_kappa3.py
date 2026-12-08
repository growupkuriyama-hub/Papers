"""Check of the abelian-congruence lemma on all three-element tables: for every congruence
theta that solvable.abelian flags as abelian, kappa_theta (bases anywhere in B, alternatives
theta-related) is at most the largest theta-class size."""
import sys, os, json, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classify import kappa_generic
from solvable import congruences, abelian
cnt = {'abelian_congruences': 0, 'violations': 0}; viol = []; dist = {}; t0 = time.time()
for vals in itertools.product(range(3), repeat=9):
    tab = [list(vals[0:3]), list(vals[3:6]), list(vals[6:9])]
    for P, cls in list(congruences(tab, 3)):
        if not abelian(tab, 3, cls): continue
        cnt['abelian_congruences'] += 1
        s = max(len(b) for b in P)
        k = kappa_generic(tab, 3, lambda p, q: cls[q] == cls[p])
        dist[(s, k)] = dist.get((s, k), 0) + 1
        if k > s: cnt['violations'] += 1; viol.append((vals, [sorted(b) for b in P], k))
print(cnt, {str(k): v for k, v in sorted(dist.items())}, '(%.0fs)' % (time.time() - t0))
json.dump({'counts': cnt, 'dist': {str(k): v for k, v in dist.items()}, 'violations': viol},
          open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'abelian_kappa3.json'), 'w'))
