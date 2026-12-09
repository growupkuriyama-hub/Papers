"""Finite controls for the many-sentinel proof; not a proof of the theorem."""
from itertools import permutations, product
from math import gcd
from random import Random

RNG = Random(20261209)
G = tuple(permutations(range(3)))
ONE = G[0]


def mul(a, b):
    return tuple(a[b[i]] for i in range(3))


def inv(a):
    return tuple(a.index(i) for i in range(3))


def matrix_product(a, b, p):
    return (a[0], mul(mul(a[1], p[a[2]][b[0]]), b[1]), b[2])


def rees_check():
    """Use a genuinely nonabelian group and random nonrectangular matrices."""
    checks = 0
    for _ in range(4000):
        p = [[RNG.choice(G) for _ in range(3)] for _ in range(3)]
        i, j = RNG.randrange(3), RNG.randrange(3)
        k = (i, inv(p[j][i]), j)
        assert matrix_product(k, k, p) == k
        gaps = [(RNG.randrange(3), RNG.choice(G), RNG.randrange(3)) for _ in range(7)]
        sandwich = [matrix_product(matrix_product(k, u, p), k, p) for u in gaps]
        # Baseline type between any adjacent anchors is k (pure e is identity).
        # A neutral consecutive range gives exact k in the full Rees matrix semigroup.
        prefix = [k]
        for u in sandwich:
            prefix.append(matrix_product(prefix[-1], u, p))
        x, y = next((x, y) for x in range(8) for y in range(x + 1, 8) if prefix[x] == prefix[y])
        result = k
        for u in gaps[x:y]:
            result = matrix_product(matrix_product(result, u, p), k, p)
        assert result == k
        checks += 1
    # Negative control: replacing even one gap need not preserve the sandwich value.
    flip = (1, 0, 2)
    p = [[ONE, ONE], [ONE, flip]]
    k = (1, flip, 1)
    u = (0, ONE, 0)
    assert matrix_product(u, u, p) == u
    assert matrix_product(matrix_product(k, u, p), k, p) == (1, ONE, 1) != k
    return checks


def grid_check(points, n, h):
    """Build all good scales; check density, radix jumps, and literal filler."""
    base = 4 * (h + 2)
    top, j = 1, 0
    while top < n:
        top *= base
        j += 1
    m = len(points)
    d0 = min(y - x for x, y in zip(points, points[1:]))
    d = gcd(*(x - points[0] for x in points))
    good, bad = [], 0
    width = 1
    for i in range(j):
        cells = {}
        for x in points:
            parent, child = divmod(x // width, base)
            cells.setdefault(parent, {}).setdefault(child, x)
        choices = next((p for p in cells.values() if len(p) >= 2 * h + 3), None)
        if choices is None:
            bad += 1
        else:
            anchors = [choices[c] for c in sorted(choices)[::2]][:h+2]
            assert len(anchors) == h + 2
            assert min(y - x for x,y in zip(anchors, anchors[1:])) >= width
            # Weights of the actual shortened gaps could be arbitrary group values.
            # For the scale inequality all possible neutral intervals must qualify.
            for x, y in product(anchors, repeat=2):
                if x < y:
                    assert width + d0 <= y - x + d0 < base * width + d0
            xs = [RNG.randrange(h) for _ in range(h + 1)]
            seen, val = {0: 0}, 0
            for y, x in enumerate(xs, 1):
                val = (val + x) % h
                if val in seen:
                    value = anchors[y] - anchors[seen[val]] + d0
                    break
                seen[val] = y
            assert value % d == 0
            good.append((i, value))
        width *= base
    assert m * 2**bad <= top <= base * n
    if good:
        denoms = [v for _, v in good]
        assert denoms[0] <= base**(bad + 1) + d0
        assert all(y <= (base**(bad + 2) + d0) * x for x, y in zip(denoms, denoms[1:]))
        target = n - n % d
        cutoff = target if RNG.randrange(2) else min(target, RNG.randrange(1, n + 1))
        xs = [(i, v) for i, v in good if base**i >= d0 and 4 * (base**(i + 1) + d0) <= cutoff]
        values = max(([v for i, v in xs if i % 2 == p] for p in [0, 1]), key=len)
        summed = 0
        for v in values:
            assert v > summed
            summed += v
        assert summed < cutoff
        rem = target - summed
        initial_rem = rem
        used = []
        for v in reversed(denoms):
            q, rem = divmod(rem, v)
            used.append(q * v)
            assert q <= base**(bad + 2) + d0
        assert rem % d == 0 and rem < denoms[0]
        assert sum(used) + rem == initial_rem


def grids():
    for _ in range(3500):
        n = RNG.randrange(20, 50000)
        h = RNG.randrange(1, 9)
        pts = sorted(RNG.sample(range(n), RNG.randrange(2, min(301, n+1))))
        grid_check(pts, n, h)
    # Clustered positions in a grid of exponentially large extent,
    # with digits deliberately missing at selected levels.
    for b in range(1, 200):
        n = 12**b
        points = sorted({n * i // 93 for i in range(93)} | {0, 1})
        grid_check(points, n, 1)
    return 3500 + 199


if __name__ == "__main__":
    print("Nonabelian Rees interval checks:", rees_check())
    print("Grid/selection/filler checks:", grids())
    print("Nonneutral-gap negative control: passed")
