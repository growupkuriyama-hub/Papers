"""Finite checks for the cuts in Sections 4–5 and Appendix A.

Use a tree's literal positions and a transformation's full action as
oracles. No test assumes that a new presentation is substitutable.
"""
from itertools import product, combinations
from functools import lru_cache
from random import Random

if not __debug__:
    raise SystemExit("Enable assertions.")


def postorder():
    rng = Random(208)
    cuts = targets = 0
    for _ in range(800):
        height, rank = rng.randrange(1, 7), rng.randrange(1, 5)
        data = {}

        def tree(v):
            arity = rng.randint(0, rank) if len(v)+1 < height else 0
            sons = [v+(i,) for i in range(arity)]
            for u in sons:
                tree(u)
            literal = rng.randint(int(not sons), 5)
            cost = literal+sum(data[u][1] for u in sons)
            data[v] = literal, rng.randint(1, cost), cost

        tree(())
        T = max(x[2] for x in data.values())
        n = sum(x[0] for x in data.values())
        seen = set()
        sums = [0]
        for v, (_, least, cost) in data.items():
            seen.add(v)
            front = {u for u in seen if not u or u[:-1] not in seen}
            assert len(front) <= 1+height*rank
            assert sum(data[u][1] for u in front) <= height*T
            actual = sum(data[u][1] for u in front)+sum(
                x[0] for u, x in data.items() if u not in seen)
            sums.append(sums[-1]+cost-least)
            assert n-actual == sums[-1]
            cuts += 1
        assert len(set(sums))*T >= n
        for t in range(n):
            assert 0 <= t-max(x for x in sums if x <= t) < T
            targets += 1
    print("Postorder cuts and target savings", cuts, targets)


def slots():
    # I = words containing b. Outside I every letter is a.
    cases = 0
    for n in range(1, 11):
        for text in product("ab", repeat=n):
            w = "".join(text)
            for H in range(1, 5):
                i = count = 0
                while i < n:
                    end = next((j for j in range(i+H+1, n+1)
                                if "b" in w[i:j]), None)
                    if end is None:
                        assert n-i <= H or "b" not in w[i:]
                        break
                    assert end-i == H+1 or "b" not in w[i:end-1]
                    count += 1
                    i = end
                # Compute the maximum packing directly from all intervals.
                dp = [0]
                for j in range(1, n+1):
                    dp.append(max([dp[-1]]+[dp[i]+1 for i in range(j-H)
                                            if "b" in w[i:j]]))
                assert count == dp[-1]
                cases += 1
    print("Greedy slots and independent interval packings", cases)


def profiles():
    # Compare the sets of edits with direct enumeration, including
    # occurrences where simultaneous short cuts lower the value.
    rng = Random(785)
    total = strict = minimal = 0
    for _ in range(100):
        n = 8
        # Identity powers. One allowed change per interval of a binary tree.
        unit = tuple(range(3))
        def mul(a, b):
            return tuple(b[i] for i in a)

        def below(a, b):
            return mul(a, b) == mul(b, a) == a

        edits = [(i, i+b, tuple(rng.choices(unit, k=3)))
                 for b in (1, 2, 4, 8) for i in range(0, n, b)]

        @lru_cache(None)
        def attainable(i, j):
            if i == j:
                return {unit}
            values = attainable(i+1, j).copy()
            for start, end, action in edits:
                if start == i and end <= j:
                    values.update(mul(action, t) for t in attainable(end, j))
            return values

        def profile(i, j):
            return {t for t in attainable(i, j) if mul(t, t) == t}

        for i, j in combinations(range(n+1), 2):
            E = profile(i, j)
            mins = {k for k in E if not any(p != k and below(p, k) for p in E)}
            assert mins
            for a, b in combinations(range(i, j+1), 2):
                F = profile(a, b)
                assert F <= E
                strict += int(F < E)
                if len(F) == len(E):
                    assert mins <= F
                for k in mins:
                    for p in F:
                        if below(p, k):
                            assert p == k
                            minimal += 1
                total += 1
    print("Nested profiles, strict inclusions, minimality tests", total, strict, minimal)


def cancellation():
    # Full Rees matrix semigroup over S3, with a nonconstant sandwich.
    # Right regular action with external identity, checked on the whole set.
    from itertools import permutations
    rng = Random(211)
    group = list(permutations(range(3)))
    S = list(product(range(2), group, range(2)))
    unit = (0, 1, 2)

    def mul(x, y):
        if x is None or y is None:
            return y if x is None else x
        i, g, j = x
        a, h, b = y
        f = (1, 0, 2) if j == a == 1 else unit
        return (i, tuple(h[f[g[t]]] for t in range(3)), b)

    def value(xs):
        acc = None
        for x in xs:
            acc = mul(acc, x)
        return acc

    e = (0, unit, 0)
    assert len({mul(mul(e, x), e) for x in S}) == len(group)
    assert any(mul(x, y) != mul(y, x) for x in S for y in S)
    c = len(group)
    equal = restored = 0
    for _ in range(500):
        gaps, old, new = rng.choices(S, k=c+1), rng.choices(S, k=c), rng.choices(S+[None], k=c)

        def image(sel):
            return value([gaps[0]]+[u for i in range(c)
                         for u in (new[i] if i in sel else old[i], gaps[i+1])])

        def action(x):
            return tuple(mul(q, x) for q in S+[None])

        keys = [action(value([e, image(range(i)), e])) for i in range(c+1)]
        found = False
        for i, j in combinations(range(c+1), 2):
            if keys[i] == keys[j]:
                assert action(image(range(i, j))) == action(image(()))
                equal += 1
                restored += int(i > 0)
                found = True
        assert found
    assert restored
    print("Equal sandwiches and nonempty prefixes restored", equal, restored)


if __name__ == "__main__":
    postorder()
    slots()
    profiles()
    cancellation()
