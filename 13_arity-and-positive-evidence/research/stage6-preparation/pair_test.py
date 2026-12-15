"""Check the two-edge implication on all small transformations.
Run with python3 -I pair_test.py. A finite regression, not the proof."""
from itertools import product, combinations
from math import comb

for n in (1, 2, 3):
    Q = tuple(product(range(n), repeat=n))
    def mul(x, y):
        return tuple(y[i] for i in x)
    checks = 0
    for x in Q:
        I = set(x)
        good = []
        for v in Q:
            t = mul(v, x)
            p = mul(x, t)
            assert (len(set(p)) == len(I)) == ({t[i] for i in I} == I)
            if set(p) == I:
                good.append(t)
        for a, b in product(good, repeat=2):
            assert set(mul(mul(x, a), b)) == I
            checks += 1
    print("states / two-edge chains", n, checks)

# Test the guard in PILOT section 8 on all choices of a few missing edges.
cases = 0
for n in range(3, 11):
    pairs = list(combinations(range(n), 2))
    for r in range(3, min(n, 6)+1):
        subsets = [set(combinations(S, 2)) for S in combinations(range(n), r)]
        for k in range(min(3, len(pairs)//(2*comb(r,2)))+1):
            for missing in combinations(pairs, k):
                assert 2*sum(s.isdisjoint(missing) for s in subsets) >= len(subsets)
                cases += 1
print("density checks", cases)
