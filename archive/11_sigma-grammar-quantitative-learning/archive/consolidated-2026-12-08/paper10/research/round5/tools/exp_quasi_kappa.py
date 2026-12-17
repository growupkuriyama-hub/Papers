"""kappa_D of random quasigroups (Latin squares) of order n, by the exact pair abstraction.
(Quasigroups admit no conjunctive context, so only the upper-bound side is computed.)"""
import sys, os, json, time, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classify import kappa_D
from latin import jm_random
from exp_scherk import scherk_fail
n = int(sys.argv[1]); N = int(sys.argv[2]); rng = random.Random(4000 + n)
dist = {}; worst = None; t0 = time.time()
for i in range(N):
    t = jm_random(n, 50 * n * n, rng)
    k = kappa_D([list(r) for r in t], n)
    sf = scherk_fail(t, n) is not None
    key = '%s/scherk_fail=%s' % (k, sf); dist[key] = dist.get(key, 0) + 1
    if worst is None or (k > worst[0]): worst = (k, t)
    if i % 20 == 19: print('progress', i + 1, dist, flush=True)
print('n', n, 'N', N, dist, '(%.0fs)' % (time.time() - t0))
json.dump({'n': n, 'dist': dist, 'worst': [str(worst[0]), worst[1]]}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'quasi_kappa_%d.json' % n), 'w'))
