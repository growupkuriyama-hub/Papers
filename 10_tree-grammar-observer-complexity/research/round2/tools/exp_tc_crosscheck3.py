"""Independent cross-check of solvable.abelian on three-element tables: for every table whose
full congruence 1_A is flagged abelian, generate all ternary polynomial functions p(x,y1,y2)
(closure of projections and constants under f) and test the term condition
p(a,c)=p(a,d) => p(b,c)=p(b,d) for all a,b in B and c,d in B^2 directly; also, for every table,
test it on binary polynomials p(x,y) for all flagged-abelian congruences (necessary condition)."""
import sys, os, itertools, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from solvable import congruences, abelian
def poly_clone(tab, n, k, cap=200000):
    pts = list(itertools.product(range(n), repeat=k))
    gens = {tuple(p[i] for p in pts) for i in range(k)} | {tuple([c] * len(pts)) for c in range(n)}
    S = set(gens); frontier = list(S)
    while frontier:
        new = []
        L = list(S)
        for u in frontier:
            for v in L:
                for w in (tuple(tab[a][b] for a, b in zip(u, v)), tuple(tab[a][b] for a, b in zip(v, u))):
                    if w not in S: S.add(w); new.append(w)
            if len(S) > cap: return None, pts
        frontier = new
    return S, pts
def tc(S, pts, cls, k):
    ix = {p: i for i, p in enumerate(pts)}; n = 3
    for f in S:
        for a in range(n):
            for b in range(n):
                if cls[a] != cls[b]: continue
                for c in itertools.product(range(n), repeat=k - 1):
                    for d in itertools.product(range(n), repeat=k - 1):
                        if any(cls[x] != cls[y] for x, y in zip(c, d)): continue
                        if f[ix[(a,) + c]] == f[ix[(a,) + d]] and f[ix[(b,) + c]] != f[ix[(b,) + d]]: return False
    return True
cnt = {'full_abelian_tables': 0, 'ternary_tc_fail': 0, 'clone_too_big': 0, 'flagged_pairs': 0, 'binary_tc_fail': 0}
t0 = time.time()
for vals in itertools.product(range(3), repeat=9):
    tab = [list(vals[0:3]), list(vals[3:6]), list(vals[6:9])]
    S2, pts2 = None, None
    for P, cls in list(congruences(tab, 3)):
        if not abelian(tab, 3, cls): continue
        cnt['flagged_pairs'] += 1
        if S2 is None: S2, pts2 = poly_clone(tab, 3, 2)
        if not tc(S2, pts2, cls, 2): cnt['binary_tc_fail'] += 1
        if len(P) == 1:
            cnt['full_abelian_tables'] += 1
            S3, pts3 = poly_clone(tab, 3, 3)
            if S3 is None: cnt['clone_too_big'] += 1
            elif not tc(S3, pts3, cls, 3): cnt['ternary_tc_fail'] += 1
print(cnt, '(%.0fs)' % (time.time() - t0))
json.dump(cnt, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'tc_crosscheck3.json'), 'w'))
