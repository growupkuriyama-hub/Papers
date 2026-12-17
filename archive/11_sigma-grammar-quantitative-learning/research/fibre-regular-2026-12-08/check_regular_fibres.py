"""Finite checks for the regular evidence theorem, its profiles and its barrier."""
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import product, permutations
from random import Random


def shortest(gens, mul):
    paths = {}
    queue = deque((v, (i,)) for i, v in enumerate(gens))
    while queue:
        v, w = queue.popleft()
        if v in paths:
            continue
        paths[v] = w
        queue.extend((mul(v, z), (*w, i)) for i, z in enumerate(gens))
    return paths


def primitive(w):
    return next(w[:d] for d in range(1, len(w) + 1)
                if len(w) % d == 0 and w == w[:d] * (len(w) // d))


def fibre_ok(gens, mul, e, example):
    root = primitive(example)
    queue = deque((v, 1 % len(root) if i == root[0] else -1) for i, v in enumerate(gens))
    seen = set()
    while queue:
        v, j = queue.popleft()
        if (v, j) in seen:
            continue
        seen.add((v, j))
        if v == e and j != 0:
            return False
        queue.extend((mul(v, z), (j + 1) % len(root) if j >= 0 and i == root[j] else -1)
                     for i, z in enumerate(gens))
    return True


def principal_ideals(elements, mul):
    return {x: frozenset({x} | {mul(x, b) for b in elements}
                        | {mul(a, x) for a in elements}
                        | {mul(mul(a, x), b) for a in elements for b in elements})
            for x in elements}


def block_profile(elements, K, gens, mul):
    inds = {v: j for j, v in enumerate(elements)}
    x = tuple(min(2, gens.count(v)) for v in elements)
    seen, n = {}, 1
    while x not in seen:
        seen[x] = n
        E = [v for v, j in inds.items() if x[j] and v not in K]
        if (all(x[inds[v]] == 1 and mul(v, v) == v for v in E)
                and all(mul(v, w) in K for v in E for w in E if v != w)):
            return n, len(seen)
        y = [0] * len(x)
        for v, j in inds.items():
            for a in gens:
                k = inds[mul(v, a)]
                y[k] = min(2, y[k] + x[j])
        x = tuple(y)
        n += 1
    return None, len(seen)


def test_inverse():
    maps = tuple(w for w in product((-1, 0, 1), repeat=2)
                 if w[0] != w[1] or w[0] == -1)

    def mul(a, b):
        return tuple(b[t] if t >= 0 else -1 for t in a)

    def inv(a):
        return tuple(a.index(j) if j in a else -1 for j in range(2))

    counts = Counter()
    for mask in range(1, 1 << len(maps)):
        S = tuple(v for j, v in enumerate(maps) if mask >> j & 1)
        if any(inv(v) not in S for v in S) or any(mul(v, w) not in S for v in S for w in S):
            continue
        J = principal_ideals(S, mul)
        K = min(J.values(), key=len)
        maxima = {J[v] for v in S if v not in K}
        incomparable = not any(a < b for a in maxima for b in maxima)
        counts["inverse subsemigroups"] += 1
        for genmask in range(1, 1 << len(S)):
            raw = tuple(v for j, v in enumerate(S) if genmask >> j & 1)
            for gens in (raw, (*raw, raw[0])):
                images = shortest(gens, mul)
                if len(images) != len(S):
                    continue
                counts["onto cases"] += 1
                F = all(fibre_ok(gens, mul, e, w) for e, w in images.items()
                        if e not in K and mul(e, e) == e)
                cycles = all(sum(J[mul(a, b)] == J[a] for b in gens if J[a] == J[b]) == 1
                             for a in gens if a not in K)
                D, _ = block_profile(S, K, gens, mul)
                assert F == (incomparable and cycles) == (D is not None)
                counts["F" if F else "not F"] += 1
                if S == maps:
                    assert not F
                    counts["full I_2, all negative"] += 1
    print("partial-bijection inverse census:", dict(counts))


def test_nonregular():
    # e acts as a left identity on r, but not as a right identity.
    T = {(0, 0): 0, (0, 1): 0, (0, 2): 0, (1, 0): 0, (2, 0): 0,
         (1, 1): 1, (1, 2): 2, (2, 1): 0, (2, 2): 0}
    mul = lambda a, b: T[a, b]
    S = (0, 1, 2)
    assert all(mul(mul(a, b), c) == mul(a, mul(b, c)) for a, b, c in product(S, repeat=3))
    assert fibre_ok((1, 2), mul, 1, (0,))
    assert block_profile(S, {0}, (1, 2), mul)[0] is None
    # A zero-annihilating spur, attached to a two-vertex Brandt cycle.
    vals = ((0, 1), (1, 0), "spur")
    def brandt(a, b):
        if not isinstance(a, tuple) or not isinstance(b, tuple) or a[1] != b[0]:
            return 0
        return (a[0], b[1])
    S = tuple(shortest(vals, brandt))
    assert block_profile(S, {0}, vals, brandt)[0] == 2
    print("nonregular profiles: zero-annihilating spur passes at D=2; F-only boundary fails")


def test_nonabelian_decoration():
    # Two orthogonal Brandt factors with cycle groups C2 and C3, over a
    # bottom copy of S3. Work directly in the generated subsemigroup of
    # (two zero-summed matrix units) times S3.
    identity = (0, 1, 2)
    tau, sigma = (1, 0, 2), (1, 2, 0)
    group = tuple(permutations(range(3)))
    def compose(x, y):
        return tuple(y[i] for i in x)
    gens = dict(a=((0, 0, 1), tau), b=((0, 1, 0), identity),
                c=((1, 0, 1), sigma), d=((1, 1, 0), identity))
    def mul(a, b):
        x, g = a
        y, h = b
        z = None if x is None or y is None or x[0] != y[0] or x[2] != y[1] else (x[0], x[1], y[2])
        return z, compose(g, h)
    paths = shortest(tuple(gens.values()), mul)
    S = tuple(paths)
    K = {v for v in S if v[0] is None}
    assert {g for _, g in K} == set(group)
    assert all(any(mul(mul(a, b), a) == a for b in S) for a in S)
    J = principal_ideals(S, mul)
    assert len(set(J.values())) == 3
    D, stages = block_profile(S, K, tuple(gens.values()), mul)
    assert D == 12
    assert all(fibre_ok(tuple(gens.values()), mul, e, w)
               for e, w in paths.items() if e not in K and mul(e, e) == e)

    @cache
    def evaluate(w):
        v = gens[w[0]]
        for a in w[1:]:
            v = mul(v, gens[a])
        return v

    blocks = ("ab"*6, "ba"*6, "cd"*6, "dc"*6, "ac"*6, "a"*12, "c"*12, "cacb"*3)
    observations = {}
    tested = 0
    for n in (1, 2, 3):
        for series in product(blocks, repeat=n):
            raw = evaluate("".join(series))
            for g in group:
                state, atoms = g, set()
                for B in series:
                    bt = evaluate(B)
                    atoms.add((state, bt) if bt not in K else None)
                    state = compose(state, bt[1])
                atom = next(iter(atoms)) if len(atoms) == 1 else None
                key = g, state, atom
                assert observations.setdefault(key, raw) == raw
                assert (atom is None) == (raw in K)
                tested += 1
    print("nonabelian lower group:", len(S), "elements,", len(K), "bottom states,",
          stages, "profiles to D=12;", tested, "group-labelled paths")


def test_rectangular_barrier():
    e, c, b = "1", (0, 0), (1, 1)
    def mul(x, y):
        return y if x == e else x if y == e else (x[0], y[1])
    assert mul(c, b) == (0, 1) and mul(b, c) == (1, 0)
    possible = {e: 1, b: 1}
    for n in range(17):
        gated = [cost for v, cost in possible.items() if mul(c, v) == mul(v, c) == c]
        assert min(possible.values()) == 1 and gated == [2**n]
        nxt = {b: 1}
        for (x, u), (y, v) in product(possible.items(), repeat=2):
            z = mul(x, y)
            nxt[z] = min(nxt.get(z, u+v), u+v)
        possible = nxt
    print("two-sided rectangular product cell: ordinary 1 versus conditioned 2^n, n=0..16")


def test_bounded_suffix():
    for ell in (1, 2, 3):
        def raw(w):
            if "b" not in w:
                return "e"
            i = w.index("b")
            tail = w[i:]
            return len(tail) if len(tail) <= ell and "a" not in tail else 0

        def state(w):
            k = len(w) - len(w.lstrip("a"))
            return "A" if k >= ell else w[:k+1+ell]

        def prepend(x, q):
            if x == "a":
                if q == "A" or q.startswith("a" * (ell - 1) + "b"):
                    return "A"
                return "a" + q
            return "b" + (("a" * ell) if q == "A" else q[:ell])

        groups, raw_variation = {}, defaultdict(set)
        cases = 0
        for tail_tuple in product("ab", repeat=2*ell):
            tail = "".join(tail_tuple)
            r = state(tail)
            for n in range(1, 8):
                for ww in product("ab", repeat=n):
                    w = "".join(ww)
                    q, atom = r, True
                    for x in reversed(w):
                        p = prepend(x, q)
                        atom &= (p == q == "A" and x == "a")
                        q = p
                    assert q == state(w + tail)
                    key = q, r, atom
                    if atom:
                        assert raw(w) == "e"
                    else:
                        pad = "a" * ell if r == "A" else r
                        assert tail.startswith(pad)
                        assert raw(w + pad) == 0
                    assert groups.setdefault(key, raw(w) if atom else raw(w + pad)) == (
                        raw(w) if atom else raw(w + pad))
                    raw_variation[key].add(raw(w))
                    cases += 1
        assert any(len(types) > 1 for types in raw_variation.values())
        print("right scanner:", ell, "bounded-suffix cuts;", cases,
              "state paths; unpadded typing fails the same comparison")


def test_bounded_fringe():
    rng = Random(20261208)
    good = {"ab", "ba"}
    blocks = sorted(good | {"bc", "ca", "aa", "cb", "ac"})
    edges = {"a": (0, 1), "b": (1, 0), "c": (0, 1)}

    def evaluate(w):
        if "c" in w[:-1] or any(edges[a][1] != edges[b][0] for a, b in zip(w, w[1:])):
            return None
        return ("r" if w[-1] == "c" else "e", edges[w[0]][0], edges[w[-1]][1])

    # Every length has a non-idempotent surviving type, hence no common
    # periodic block profile in the earlier, more restrictive sense.
    for n in range(1, 101):
        word = ("ab" * n)[0 : n-1] if n % 2 else ("ba" * n)[0 : n-1]
        assert evaluate(word + "c")[0] == "r"

    for ell in (1, 2, 3):
        m = ell + 1
        def state(w):
            B = w[0]
            if B not in good:
                assert len(w) >= m
                return "literal", w[:m]
            if len(w) >= m and all(t == B for t in w[:m]):
                return "constant", B
            j = next(j for j, t in enumerate(w) if t != B)
            assert len(w) >= j + m
            return "literal", w[:j+m]

        def pad(q):
            return (q[1],) * m if q[0] == "constant" else q[1]

        def prepend(B, q):
            return state((B,) + pad(q))

        results, unequal = {}, defaultdict(set)
        ops = 0
        rng_cases = ((tuple(rng.choices(blocks, k=2*m)),
                      tuple(rng.choices(blocks, k=2*m)),
                      tuple(rng.choices(blocks, k=rng.randint(1, 8)))) for _ in range(6500))
        same_ends = ("ba",) * (2*m)
        control_cases = ((same_ends, same_ends, ("ab",)*m + (b,) + ("ab",)*m)
                         for b in ("ab", "ba"))
        from itertools import chain
        for L, R, W in chain(rng_cases, control_cases):
            ql, qr = state(L[::-1]), state(R)
            ls, rs = [ql], [qr]
            for B in W:
                ls.append(prepend(B, ls[-1]))
            for B in reversed(W):
                rs.append(prepend(B, rs[-1]))
            assert ls[-1] == state((L+W)[::-1]) and rs[-1] == state(W+R)
            rs.reverse()
            atom = W[0] if all(
                B == W[0] and ls[j] == ls[j+1] == rs[j] == rs[j+1] == ("constant", B)
                for j, B in enumerate(W)) else None
            W_raw = evaluate("".join(W))
            key = ls[0], ls[-1], rs[0], rs[-1], atom
            if atom is None:
                lp, rp = pad(ql)[::-1], pad(qr)
                assert L[-len(lp):] == lp and R[:len(rp)] == rp
                value = evaluate("".join(lp + W + rp))
                assert value is None
            else:
                value = W_raw
                assert value is not None
            assert results.setdefault(key, value) == value
            unequal[key].add(W_raw)
            ops += 1
        assert any(len(vals) > 1 for vals in unequal.values())
        print("two-sided", ell, "fringe:", ops,
              "seeded paths on the nonregular two-phase example")


if __name__ == "__main__":
    test_inverse()
    test_nonregular()
    test_nonabelian_decoration()
    test_rectangular_barrier()
    test_bounded_suffix()
    test_bounded_fringe()
