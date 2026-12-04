#!/usr/bin/env python3
"""R2-A2: (1) is C_k = {pi in Sep : c(pi) <= k} closed under pattern deletion? minimal counterexamples.
(2) generating function F(z,q) from the inherited-sign grammar (03 Cor. A1.1) vs enumeration (n<=10).
(3) mean and max of c on Sep_n.
Grammar (power series in z, polynomial in q, truncated at z^NMAX):
  X = z + q * Y/(1-Y) * (z + X^2/(1-X))          [X = G_{-,'/'}: leaf or negative node inheriting '/']
  Y = z + X/(1-X) * (z + Y^2/(1-Y))              [Y = G_{+,'\\'}: leaf or positive node inheriting '\\']
  B+ = X/(1-X) (z + B-),  B- = Y/(1-Y) (z + B+)  [root, inherited ⊥]
  F = z + B+ + B-
"""
import itertools, sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r2_a1_cost import formula_cost, gen_sep
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10

# --- truncated bivariate series: dict {(n,k): int}
def add(a, b):
    r = collections.defaultdict(int)
    for d in (a, b):
        for key, v in d.items(): r[key] += v
    return dict(r)
def mul(a, b):
    r = collections.defaultdict(int)
    for (n1, k1), v1 in a.items():
        for (n2, k2), v2 in b.items():
            if n1+n2 <= N: r[(n1+n2, k1+k2)] += v1*v2
    return dict(r)
def geom_minus1(a):  # a/(1-a) = a + a^2 + ... (a has no constant term)
    r = {}; p = dict(a)
    while p:
        r = add(r, p); p = mul(p, a)
    return r
Z = {(1, 0): 1}
def shiftq(a): return {(n, k+1): v for (n, k), v in a.items()}
X, Y = dict(Z), dict(Z)
for _ in range(N+2):
    X2 = add(Z, shiftq(mul(geom_minus1(Y), add(Z, mul(mul(X, X), add({(0,0):1}, geom_minus1(X)))))))
    Y2 = add(Z, mul(geom_minus1(X), add(Z, mul(mul(Y, Y), add({(0,0):1}, geom_minus1(Y))))))
    X, Y = X2, Y2
GX, GY = geom_minus1(X), geom_minus1(Y)
Bp, Bm = {}, {}
for _ in range(N+2):
    Bp = mul(GX, add(Z, Bm)); Bm = mul(GY, add(Z, Bp))
F = add(Z, add(Bp, Bm))
out = {'gf_vs_enum': {}, 'hereditary': {}, 'stats': {}}
S = gen_sep(N)
for n in range(1, N+1):
    enum = collections.Counter(formula_cost(p) for p in S[n])
    gf = {k: v for (m, k), v in F.items() if m == n and v}
    ok = dict(enum) == gf
    tot = sum(enum.values()); mean = sum(k*v for k, v in enum.items())/tot
    out['gf_vs_enum'][n] = dict(match=ok, dist=dict(sorted(gf.items())))
    out['stats'][n] = dict(total=tot, mean=round(mean, 4), max=max(enum))
    print('n=%d GF==enum: %s  dist=%s  mean=%.4f  max=%d  mean/n=%.4f' % (n, ok, dict(sorted(gf.items())), mean, max(enum), mean/n))
# hereditary test
def delete(p, v): return tuple(x if x < v else x-1 for x in p if x != v)
for k in range(0, 4):
    first = None; viol = 0; checked = 0
    for n in range(2, 10):
        for p in S[n]:
            if formula_cost(p) <= k:
                checked += 1
                for v in range(1, n+1):
                    q = delete(p, v)
                    if formula_cost(q) > k:
                        viol += 1
                        if first is None: first = (''.join(map(str, p)), formula_cost(p), v, ''.join(map(str, q)), formula_cost(q))
        if first and n >= 8: break
    out['hereditary'][k] = dict(closed=(viol == 0), violations=viol, first_counterexample=first)
    print('C_%d closed under deletion (n<=9):' % k, viol == 0, ' first counterexample (pi, c, deleted label, pattern, c):', first)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'r2_a2_classes.json'), 'w'), indent=1)
