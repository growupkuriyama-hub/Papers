"""Finite checks of tags, phase maps, and critical height transitions.

This does not enumerate L_n or certify global substitution. The parser
and address arguments in the paper transport these local checks to all n.
"""
from functools import lru_cache
from itertools import product

a = ()
P = [a]
for _ in range(10):
    P.append((P[-1], P[-1]))

@lru_cache(None)
def height(t):
    return 0 if not t else 1 + max(map(height, t))

@lru_cache(None)
def size(t):
    return 1 + sum(map(size, t))

@lru_cache(None)
def contains(t, u):
    return t == u or any(contains(v, u) for v in t)


def check(name, operation, leaf, anchor, directions, variant_sets):
    @lru_cache(None)
    def value(t):
        return leaf if not t else operation(*map(value, t))

    def go(label, x, tag):
        return operation(x, value(tag)) if directions[label] == 0 else operation(value(tag), x)

    assert value(anchor) == 0
    assert directions[3] != directions[4]  # last b vs last c
    assert len({(directions[i], t) for i, ts in enumerate(variant_sets) for t in ts}) == sum(map(len, variant_sets))
    assert all(not contains(tag, anchor) for ts in variant_sets for tag in ts)
    for labels, expected in [((0, 1), (0, 1)), ((2, 3), (0, 1)), ((4,), (1, 1))]:
        for tags in product(*(variant_sets[i] for i in labels)):
            outputs = []
            for x in (0, 1):
                for i, tag in reversed(tuple(zip(labels, tags))):
                    x = go(i, x, tag)
                outputs.append(x)
            assert tuple(outputs) == expected, (name, labels, tags, outputs)

    if name in {"projection", "implication"}:
        hs = [height(ts[0]) for ts in variant_sets]
        adjacent = [(0, 1), (2, 3)] + list(product((1, 3, 4), (0, 2, 4)))
        assert all(hs[i] - hs[j] != 1 for i, j in adjacent)
        assert all(h - height(ch) != 1 for h in hs for ch in anchor)
        assert height(anchor) > max(hs)
        n = 3
        costs = [1 + size(ts[0]) for ts in variant_sets]
        rare = size(anchor) + 2**n * sum(costs[:2]) + 2 * (2**n-1) * sum(costs[2:4])
        short = size(anchor) + sum(costs[:2]) + 2*n*costs[4]
        if name == "projection":
            assert rare == 1727 + 330*2**n and short == 2057 + 1024*n
        else:
            assert rare == 241 + 352*2**n and short == 593 + 64*n
    else:
        H = height(anchor) - 1
        assert value(P[H]) == 1 and value(P[H-1]) == 0
        for ts in variant_sets:
            left, right = ts
            assert left[::-1] == right and left[0] != left[1]
            for t in ts:
                assert height(t) == height(anchor) and t != P[H+1]
                assert min(map(height, t)) < H and max(map(height, t)) == H
                # A perfect descending path requires a unit height drop across
                # its first two nearest siblings. Neither entrance permits it.
                for v, w in (t, t[::-1]):
                    if v:
                        assert height(w) != height(v)
    print(name, leaf, "PASS")


check("projection", lambda x,y: 1-x, 0, P[10], [0,0,0,0,1],
      [(P[j],) for j in (0,2,4,6,8)])
check("implication", lambda x,y: 1-x or y, 0, (P[8],a), [1,1,1,1,0],
      [(P[j],) for j in (5,3,6,2,4)])
for leaf, H, js in [(0,9,(0,2,4,6,1)), (1,8,(1,5,3,7,0))]:
    check("NAND", lambda x,y: 1-(x&y), leaf, P[H+1], [1,1,1,1,0],
          [((P[H],P[j]),(P[j],P[H])) for j in js])
