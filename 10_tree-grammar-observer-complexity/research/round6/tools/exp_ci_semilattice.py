"""Commutative idempotent operations on n = 3, 4 elements (all): is there a two-element set {p,q}
and a binary linear polynomial (classify.binary_maps with an outer translation) acting on it as a
semilattice?  Compared with being a quasigroup."""
import sys, os, json, itertools, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
from classify import binary_maps
def two_semilattice(tab, n):
    P, maps = binary_maps(tab, n)
    for m in maps:
        for u in P:
            mu = tuple(u[v] for v in m)
            for p in range(n):
                for q in range(n):
                    if p != q and mu[p * n + p] == p and mu[p * n + q] == q and mu[q * n + p] == q and mu[q * n + q] == q:
                        return (p, q)
    return None
out = {}
for n in (3, 4):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]; cnt = {}; t0 = time.time()
    for vals in itertools.product(range(n), repeat=len(pairs)):
        t = [[None] * n for _ in range(n)]
        for i in range(n): t[i][i] = i
        for (i, j), v in zip(pairs, vals): t[i][j] = t[j][i] = v
        q = all(sorted(r) == list(range(n)) for r in t)
        s = two_semilattice(t, n) is not None
        k = 'quasigroup=%s/2-semilattice=%s' % (q, s); cnt[k] = cnt.get(k, 0) + 1
    out[n] = cnt; print(n, cnt, '(%.0fs)' % (time.time() - t0), flush=True)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'ci_semilattice.json'), 'w'))
