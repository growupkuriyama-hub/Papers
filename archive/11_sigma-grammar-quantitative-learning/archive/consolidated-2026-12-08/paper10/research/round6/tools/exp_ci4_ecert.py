"""All 4096 commutative idempotent operations on four elements: certificate kinds of ecert."""
import sys, os, json, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ecert import ecert
n = 4; pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]; cnt = {}; t0 = time.time()
for vals in itertools.product(range(n), repeat=6):
    t = [[None] * n for _ in range(n)]
    for i in range(n): t[i][i] = i
    for (i, j), v in zip(pairs, vals): t[i][j] = t[j][i] = v
    c = ecert(t, n); k = c[0] if c else 'none'; cnt[k] = cnt.get(k, 0) + 1
print(cnt, '(%.0fs)' % (time.time() - t0))
json.dump(cnt, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'ci4_ecert.json'), 'w'))
