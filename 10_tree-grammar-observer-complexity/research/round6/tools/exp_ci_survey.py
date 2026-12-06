"""Random commutative idempotent operations on n elements: quasigroup, or certified conjunctive
context (ecert), or neither."""
import sys, os, json, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ecert import ecert
n, N, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(seed)
cnt = {}; unc = []; t0 = time.time()
for it in range(N):
    t = [[None] * n for _ in range(n)]
    for i in range(n):
        t[i][i] = i
        for j in range(i + 1, n): t[i][j] = t[j][i] = rng.randrange(n)
    q = all(sorted(r) == list(range(n)) for r in t)
    c = None if q else ecert(t, n)
    k = 'quasigroup' if q else (c[0] if c else 'uncertified'); cnt[k] = cnt.get(k, 0) + 1
    if not q and not c: unc.append(t)
print('n', n, 'N', N, cnt, '(%.0fs)' % (time.time() - t0))
json.dump({'n': n, 'counts': cnt, 'uncertified': unc[:20]}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'ci_survey_%d.json' % n), 'w'))
