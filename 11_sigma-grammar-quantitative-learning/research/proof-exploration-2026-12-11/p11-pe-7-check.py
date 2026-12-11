"""Finite checks of the paired-splice proof; not a proof of the reduction."""
from itertools import permutations, product
from random import Random

ONE = (0, 1, 2)
GROUP = tuple(permutations(ONE))
t = (1, 0, 2)
r = (1, 2, 0)
P = ((ONE, ONE), (ONE, r))
ID = "adjoined identity"

def compose(g, h):
    return tuple(g[h[i]] for i in ONE)

def inv(g):
    return tuple(g.index(i) for i in ONE)

def mul(x, y):
    if x == ID: return y
    if y == ID: return x
    i, g, j = x
    k, h, l = y
    return i, compose(compose(g, P[j][k]), h), l

K = list(product(range(2), GROUP, range(2)))
S = [ID, *K]

def prod(xs):
    a = ID
    for b in xs: a = mul(a, b)
    return a

def act(g, x):
    return x[0], compose(g, x[1]), x[2]

for x, y, z in product(S, repeat=3):
    assert mul(mul(x, y), z) == mul(x, mul(y, z))

for g, x, y in product(GROUP, K, S):
    assert act(g, mul(x, y)) == mul(act(g, x), y)

def verify(a, old, new):
    op, np = a[0], a[0]
    seen = {}
    rat = []
    for j in range(len(a)):
        assert op[::2] == np[::2]
        v = compose(np[1], inv(op[1]))
        rat.append(v)
        if v in seen:
            i = seen[v]
            mixed = [a[0]]
            for k in range(len(old)):
                mixed.extend((new[k] if i <= k < j else old[k], a[k+1]))
            assert prod(mixed) == prod([a[0]] + [v for k in range(len(old)) for v in (old[k], a[k+1])])
        else:
            seen[v] = j
        if j < len(old):
            op = mul(mul(op,old[j]),a[j+1])
            np = mul(mul(np,new[j]),a[j+1])
    assert len(set(rat)) < len(rat)

assert compose(t, r) != compose(r, t)
# Failure without a shared final anchor: the column changes.
assert mul((0, ONE, 0), (0, ONE, 0))[2] != mul((0, ONE, 0), (0, ONE, 1))[2]
rng=Random(20261211)
for _ in range(5000):
    a = rng.choices(K, k=7)
    old = [prod(rng.choices(S, k=4)) for _ in range(6)]
    new = [prod(rng.choices(S, k=2)) for _ in range(6)]
    verify(a, old, new)
print("15625 associativity checks, 3600 equivariance checks, 5000 nonrectangular S3 splice instances, 1 no-anchor counterexample")
