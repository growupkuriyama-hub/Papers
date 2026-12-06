"""Same extensions as exp_ci_ext.py, without the (slow) full classifier: kappa_theta for the
kernel theta of the projection (exact pair abstraction), whether theta is abelian / cancellative,
and whether a mixed chain exists.  The quotient is the Steiner quasigroup on Z3 (affine, P)."""
import sys, os, json, time, random, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classify import kappa_generic
from solvable import abelian_M
from mixed import mixed_chain, cancellative
st = lambda x, y: (-x - y) % 3
N = int(sys.argv[1]); rng = random.Random(int(sys.argv[2]))
els = [(a, k) for a in range(3) for k in range(3)]; ix = {e: i for i, e in enumerate(els)}
cnt = {}; recs = []; t0 = time.time()
for it in range(N):
    phi = {}
    for a in range(3): phi[(a, a)] = {(k, l): st(k, l) for k in range(3) for l in range(3)}
    for a, b in itertools.combinations(range(3), 2):
        phi[(a, b)] = {(k, l): rng.randrange(3) for k in range(3) for l in range(3)}
        phi[(b, a)] = {(l, k): v for (k, l), v in phi[(a, b)].items()}
    tab = tuple(tuple(ix[(st(a, b), phi[(a, b)][(k, l)])] for (b, l) in els) for (a, k) in els)
    cls = {i: els[i][0] for i in range(9)}
    k = kappa_generic([list(r) for r in tab], 9, lambda p, q: cls[p] == cls[q], cap=40, rounds=80)
    ab = abelian_M([list(r) for r in tab], 9, cls); ca = cancellative([list(r) for r in tab], 9, cls)
    m = mixed_chain(tab, 9)
    key = 'kappa=%s/abelian=%s/canc=%s/chain=%s' % (k, ab, ca, m is not None); cnt[key] = cnt.get(key, 0) + 1
    recs.append({'table': tab, 'kappa': str(k), 'abelian': ab, 'canc': ca, 'chain': m})
print('summary', N, cnt, '(%.0fs)' % (time.time() - t0))
json.dump({'counts': cnt, 'records': recs}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'ci_ext2_%s.json' % sys.argv[2]), 'w'))
