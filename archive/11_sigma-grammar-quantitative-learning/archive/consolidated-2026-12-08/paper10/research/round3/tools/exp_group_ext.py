"""Group-word extensions Q x G with Q = Z2 (affine quotient operation) and G = S3:
f((a,x),(b,y)) = (g(a,b), W_{a,b}(x,y)), where for each (a,b) the map W_{a,b} is a random
linear word operation on S3 (random constants, random order of the two arguments, random
endomorphisms or anti-endomorphisms).  For each instance we compute, with the exact pair
abstraction of Proposition 5.20(2) (classify.kappa_generic), the number kappa_theta for the
kernel theta of the projection to Q, and check kappa_theta <= |G| = 6 as Theorem 3.14 predicts
for sequentially abelian congruences.  We also record whether theta is abelian in the usual sense."""
import sys, os, random, itertools, json, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
from classify import kappa_generic
from solvable import abelian_M
S3 = list(itertools.permutations(range(3)))
mul = lambda p, q: tuple(p[q[i]] for i in range(3))          # (p*q)(i) = p(q(i))
inv = lambda p: tuple(sorted(range(3), key=lambda i: p[i]))
e = (0, 1, 2)
def is_endo(m): return all(m[mul(p, q)] == mul(m[p], m[q]) for p in S3 for q in S3)
cands = []
for img in itertools.product(S3, repeat=6):
    m = dict(zip(S3, img))
    if is_endo(m): cands.append(m)
endos = cands
anti = [{p: m[inv(p)] for p in S3} for m in endos]
maps = endos + anti
CH = int(sys.argv[1]); N = int(sys.argv[2]); random.seed(900 + CH)
els = [(a, x) for a in range(2) for x in S3]; idx = {v: i for i, v in enumerate(els)}
res = {'instances': 0, 'kappa_dist': {}, 'violations': 0, 'theta_abelian': 0}
t0 = time.time()
for it in range(N):
    A, Bc, C = random.randrange(2), random.randrange(2), random.randrange(2)
    W = {}
    for a in range(2):
        for b in range(2):
            g0, g1, g2 = (random.choice(S3) for _ in range(3))
            p1, p2 = random.choice(maps), random.choice(maps)
            sw = random.randrange(2)
            W[(a, b)] = (g0, g1, g2, p1, p2, sw)
    def f(u, v):
        (a, x), (b, y) = u, v
        g0, g1, g2, p1, p2, sw = W[(a, b)]
        s, t = (y, x) if sw else (x, y)
        return ((A * a + Bc * b + C) % 2, mul(mul(mul(mul(g0, p1[s]), g1), p2[t]), g2))
    tab = [[idx[f(u, v)] for v in els] for u in els]
    cls = {i: els[i][0] for i in range(12)}
    k = kappa_generic(tab, 12, lambda p, q: cls[p] == cls[q], cap=40, rounds=80)
    res['instances'] += 1
    res['kappa_dist'][str(k)] = res['kappa_dist'].get(str(k), 0) + 1
    if k > 6: res['violations'] += 1
    if abelian_M(tab, 12, cls): res['theta_abelian'] += 1
    print(it, k, flush=True)
print('summary', res, '(%.0fs)' % (time.time() - t0))
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'group_ext_%d.json' % CH), 'w'))
