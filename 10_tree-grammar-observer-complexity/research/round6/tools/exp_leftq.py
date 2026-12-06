"""Families on four elements: P/E classification versus the decidable mixed-chain condition.
kind = leftq (every row a permutation), comm (commutative), idem (idempotent), commidem."""
import sys, os, json, time, random, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classify import classify
from mixed import mixed_chain
kind, n, N, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(seed)
def sample():
    if kind == 'leftq':
        return tuple(tuple(rng.sample(range(n), n)) for _ in range(n))
    t = [[rng.randrange(n) for _ in range(n)] for _ in range(n)]
    if kind in ('idem', 'commidem'):
        for i in range(n): t[i][i] = i
    if kind in ('comm', 'commidem'):
        for i in range(n):
            for j in range(i): t[i][j] = t[j][i]
    return tuple(tuple(r) for r in t)
cnt = {}; interesting = []; t0 = time.time()
for i in range(N):
    t = sample(); c = classify(t, n); m = mixed_chain(t, n)
    key = '%s/%s' % (c[0], 'chain' if m is not None else 'nochain')
    cnt[key] = cnt.get(key, 0) + 1
    if (c[0] == 'P') != (m is not None) or c[0] == '?':
        interesting.append({'table': t, 'class': str(c)[:300], 'chain': m})
    if i % 100 == 99: print('progress', i + 1, cnt, flush=True)
print(kind, n, N, cnt, 'interesting', len(interesting), '(%.0fs)' % (time.time() - t0))
json.dump({'kind': kind, 'n': n, 'counts': cnt, 'interesting': interesting[:50]},
          open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'family_%s_%d_%d.json' % (kind, n, seed)), 'w'))
