"""All 4^6 commutative idempotent binary operations on four elements: P/E versus mixed chain."""
import sys, os, json, time, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classify import classify
from mixed import mixed_chain
n = 4; pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
cnt = {}; interesting = []; t0 = time.time()
for vals in itertools.product(range(n), repeat=len(pairs)):
    t = [[None] * n for _ in range(n)]
    for i in range(n): t[i][i] = i
    for (i, j), v in zip(pairs, vals): t[i][j] = t[j][i] = v
    t = tuple(tuple(r) for r in t)
    c = classify(t, n); m = mixed_chain(t, n)
    key = '%s/%s' % (c[0], 'chain' if m is not None else 'nochain'); cnt[key] = cnt.get(key, 0) + 1
    if (c[0] == 'P') != (m is not None) or c[0] == '?': interesting.append({'table': t, 'class': str(c)[:300], 'chain': m})
print('commutative idempotent, n=4, all', cnt, 'interesting', len(interesting), '(%.0fs)' % (time.time() - t0))
json.dump({'counts': cnt, 'interesting': interesting}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'commidem4_all.json'), 'w'))
