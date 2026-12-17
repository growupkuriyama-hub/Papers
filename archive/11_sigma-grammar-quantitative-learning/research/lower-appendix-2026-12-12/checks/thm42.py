"""Finite checks for Theorem 4.2 on the worked instance of Appendix A:
s2 : {a,b,c}^+ -> U1, a,b |-> 1, c |-> 0; w1=a, w2=b, ell=3, Xi=c.
"""
import itertools, sys
from collections import defaultdict
sys.path.insert(0, '.')
from lemma41 import W  # noqa: E402  (module also runs its own checks when imported? no: guarded below)

w1, w2, ell, Xi = 'a', 'b', 3, 'c'
A = w1 * ell + w2
B = w2 + w1 * ell
d, t = len(A), len(Xi)
r = t + 8
M = B + A * r + B
P = {'l': A + A, 'b': A + B, 'c': B + A}
J = {'l': A * t, 'b': A * t, 'c': Xi * d}
C = {s: M + P[s] + J[s] + P[s] for s in 'lbc'}
kappa = (r + 6 + t) * d
k0 = len(M) + 2 * d
assert all(len(C[s]) == kappa for s in 'lbc') and (kappa, k0) == (64, 52)

def typ(w):  # U1: 1 unless a c occurs
    return 0 if 'c' in w else 1

def primitive(w):
    return all(w != w[:p] * (len(w) // p) for p in range(1, len(w)) if len(w) % p == 0)

assert primitive(A) and A != B and typ(A) == typ(B) == 1
# Lean-style criterion: u^ell v with ell|u| >= |v| + 2|u|
assert ell * len(w1) >= len(w2) + 2 * len(w1)

def enc(z):
    return ''.join(C[s] for s in z)

# (1) identification: prefix length >= k0 (resp. suffix starting <= kappa-2d) determines sigma
for L in range(kappa + 1):
    pre = {C[s][:L] for s in 'lbc'}
    suf = {C[s][kappa - L:] for s in 'lbc'}
    if L >= k0:
        assert len(pre) == 3
    if L >= kappa - k0:
        assert len(suf) == 3
min_pre = min(L for L in range(kappa + 1) if len({C[s][:L] for s in 'lbc'}) == 3)
min_suf = min(L for L in range(kappa + 1) if len({C[s][kappa - L:] for s in 'lbc'}) == 3)

# (2) synchronization: every occurrence of A^r in any codeword concatenation is designated
Ar = A * r
for m in range(1, 5):
    for z in itertools.product('lbc', repeat=m):
        e = enc(z)
        p = e.find(Ar)
        while p != -1:
            assert p % kappa == d, (z, p)
            p = e.find(Ar, p + 1)

# (3) token count and length identity
def count_before(pi):
    return pi // kappa + (1 if pi % kappa > k0 else 0)
for p1 in range(0, 5 * kappa):
    for p2 in range(p1, 5 * kappa, 7):
        m = count_before(p2) - count_before(p1)
        assert m == sum(1 for j in range(6) if p1 <= j * kappa + k0 < p2)
        a1, a2 = p1 % kappa, p2 % kappa
        lhs = p2 - p1
        rhs = m * kappa + a2 - a1 - kappa * ((a2 > k0) - (a1 > k0))
        assert lhs == rhs

# (4) substitutability of L_n and L_n^- (untyped), type separation
def substitutable(lang, typed=False):
    dist = defaultdict(set)
    for w in lang:
        n = len(w)
        for i in range(n + 1):
            u = w[:i]
            for j in range(i, n + 1):
                dist[w[i:j]].add((u, w[j:]))
    ctx = defaultdict(list)
    for x, D in dist.items():
        fd = frozenset(D)
        for c in D:
            key = (c, typ(x)) if typed else c
            if typed and not x:
                continue
            ctx[key].append(fd)
    return all(all(f == fs[0] for f in fs) for fs in ctx.values()), len(dist)

for n in range(1, int(sys.argv[1]) + 1):
    Ln = {enc(z) for z in W(n)}
    wn = enc(next(z for z in W(n) if 'c' not in z))
    Lm = Ln - {wn}
    assert {w for w in Ln if typ(w) == 0} == Lm and len(wn) == kappa * (3 * 2 ** n - 2)
    ok1, f1 = substitutable(Ln)
    ok2, f2 = substitutable(Lm, typed=True)
    ok3, _ = substitutable(Lm)
    assert not ok3 or n == 1
    assert ok1 and ok2
    print(f'n={n}: |L_n|={len(Ln)}, max length={max(map(len, Ln))}, factors {f1}/{f2}: L_n untyped-substitutable, L_n^- typed-only: OK')

print(f'kappa={kappa}, kappa0={k0}, |M|={len(M)}; minimal identifying prefix {min_pre}, suffix {min_suf}')
print('identification, synchronization (all codeword strings of length <=4), token count: OK')
