#!/usr/bin/env python3
"""Finite checks for positive-exponent acceptance; no theorem prover."""
from itertools import product, combinations


def feature(a, b, final, types):
    n = len(a)
    identity = tuple(range(n))

    def mul(left, right):
        return tuple(right[i] for i in left)

    actions = (a, b)
    tagged = set(zip(actions, types))
    frontier = list(tagged)
    while frontier:
        action, kind = frontier.pop()
        for gen, gen_type in zip(actions, types):
            nxt = (mul(action, gen), kind | gen_type)
            if nxt not in tagged:
                tagged.add(nxt)
                frontier.append(nxt)
    suffix = {identity} | {f for f, _ in tagged}
    prefix = {f[0] for f in suffix}

    def dist(f):
        return frozenset((p, g) for p in prefix for g in suffix
                         if final & (1 << g[f[p]]))

    dist_of = {f: dist(f) for f in suffix}
    for (f, k), (g, j) in combinations(tagged, 2):
        p, q = dist_of[f], dist_of[g]
        if k == j and p & q and p != q:
            return None

    power = [identity]
    for _ in range(12):
        power.append(mul(power[-1], a))
    if not dist_of[a]:
        return 0, 0
    rho = next((i for i in range(1, n**n + 1)
                if dist_of[a] == dist_of[power[i + 1]]), None)
    checks = 0
    for z, _ in tagged:
        acc = [dist_of[mul(f, z)] for f in power]
        for i, j in combinations(range(1, len(power)), 2):
            period = rho is not None and (j - i) % rho == 0
            p, q = acc[i], acc[j]
            assert (bool(p & q) == (period and bool(p)))
            if period:
                assert p == q
            checks += 1
    return 1, checks


totals = [0, 0]
tables = 0
for n in (1, 2):
    transformations = list(product(range(n), repeat=n))
    for a, b, final, types in product(
        transformations, transformations, range(2**n),
        ((0, 0), (0, 1), (1, 0), (1, 1))
    ):
        tables += 1
        result = feature(a, b, final, types)
        if result:
            for i in range(2):
                totals[i] += result[i]
print(f"{tables} typed DFAs; {totals[0]} admissible with visible a; "
      f"{totals[1]} positive exponent comparisons")

# Start, positive a-prefix, accepting b, dead.
a, b, final = (1, 1, 3, 3), (3, 2, 3, 3), 1 << 2
assert tuple(a[i] for i in a) == a  # a and aa have the same transition type
assert tuple(b[i] for i in a) != b  # ab and b have different types
assert not final & (1 << b[0])
assert final & (1 << b[a[0]])
assert final & (1 << b[a[a[0]]])
print("Exponent-zero negative control: b rejected, ab and aab accepted.")
