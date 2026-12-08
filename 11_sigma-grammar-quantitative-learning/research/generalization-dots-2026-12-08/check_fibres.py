"""Finite regressions for the exact fibre test and for selected coded languages."""
from collections import defaultdict, deque
from functools import cache
from itertools import product
from random import Random

def compose(a, b):
    return tuple(a[i] for i in b)

def closure(gens, mul):
    elems = set(gens)
    q = deque(elems)
    while q:
        s = q.popleft()
        for g in gens:
            t = mul(s, g)
            if t not in elems:
                elems.add(t)
                q.append(t)
    return elems

def primitive(w):
    return next(w[:j] for j in range(1, len(w) + 1)
                if len(w) % j == 0 and w == w[:j] * (len(w) // j))

def shortest(gens, mul):
    out = {}
    q = deque((a, (i,)) for i, a in enumerate(gens))
    while q:
        s, w = q.popleft()
        if s in out:
            continue
        out[s] = w
        q.extend((mul(s, a), w + (i,)) for i, a in enumerate(gens))
    return out

def outside(gens, mul, e, root):
    q = deque([(None, 0, ())])
    seen = set()
    m = len(root)
    while q:
        s, phase, w = q.popleft()
        if (s, phase) in seen:
            continue
        seen.add((s, phase))
        if s == e and phase != 0:
            return w
        for i, a in enumerate(gens):
            p = (phase + 1) % m if phase >= 0 and i == root[phase] else -1
            q.append((a if s is None else mul(s, a), p, w + (i,)))
    return None

def bad_and_f(gens, mul):
    routes = shortest(gens, mul)
    infos = {}
    for e in routes:
        if mul(e, e) != e:
            continue
        local = {mul(mul(e, s), e) for s in routes}
        if local == {e}:
            continue
        units = {u for u in local if any(mul(u, v) == mul(v, u) == e for v in local)}
        if units != local:
            w = routes[e]
            rr = primitive(w)
            counter = outside(gens, mul, e, rr)
            if counter is not None:
                assert w + counter != counter + w
            infos[e] = (rr, counter, units)
    return infos

def evaluate(gens, mul, w):
    it = iter(w)
    out = gens[next(it)]
    for i in it:
        out = mul(out, gens[i])
    return out

def test_rotations(gens, mul, infos):
    verified = 0
    for e, (r, counter, units) in infos.items():
        if counter is not None:
            continue
        for j in range(1, len(r)):
            t = r[j:] + r[:j]
            s = evaluate(gens, mul, t)
            f = s
            while mul(f, f) != f:
                f = mul(f, s)
            rr, bad, uf = infos[f]
            assert rr == t and bad is None and len(uf) == len(units)
            verified += 1
    return verified

def test_strings():
    rand = Random(20261208)
    result = defaultdict(int)
    for d in range(2, 6):
        for k in range(2, 5):
            for _ in range(14):
                gens = [tuple(rand.randrange(d) for _ in range(d)) for _ in range(k)]
                assert closure(gens, compose) == shortest(gens, compose).keys()
                infos = bad_and_f(gens, compose)
                ok = not any(c is not None for _, c, _ in infos.values())
                result["LG" if not infos else "nonLG_F" if ok else "nonLG_notF"] += 1
                result["rotations"] += test_rotations(gens, compose, infos)
    print("random morphisms d=2..5, alphabet size=2..4 (seed 20261208):", dict(result))

def tree_frame_types(d, ops, leaves):
    counts = [0] * d
    while True:
        nxt = [min(2, leaves.count(v)) for v in range(d)]
        for arity, table in ops:
            for args in product(range(d), repeat=arity):
                m = 1
                for j in args:
                    m *= counts[j]
                nxt[table[args]] = min(2, nxt[table[args]] + m)
        if nxt == counts:
            break
        counts = nxt
    if 0 in counts:
        return None
    gens = []
    for arity, table in ops:
        for hole in range(arity):
            for fixed in product(range(d), repeat=arity-1):
                vals = tuple(table[fixed[:hole] + (v,) + fixed[hole:]] for v in range(d))
                multiplicity = 1
                for x in fixed:
                    multiplicity *= counts[x]
                gens.extend([vals] * min(2, multiplicity))
    return gens

def test_trees():
    total = 0
    nbad = 0
    for u in product(range(2), repeat=2):
        for f in product(range(2), repeat=4):
            for leaves in ([0], [1], [0, 1]):
                ops = [(1, dict(zip(product(range(2), repeat=1), u))),
                       (2, dict(zip(product(range(2), repeat=2), f)))]
                gens = tree_frame_types(2, ops, leaves)
                if gens is None:
                    continue
                info = bad_and_f(gens, compose)
                if info:
                    nbad += 1
                    condition = not any(c is not None for _, c, _ in info.values())
                    assert condition == (len(set(u)) == 2 and len(set(f)) == 1)
                total += 1
    rand = Random(20261208 + 1)
    more = defaultdict(int)
    for d in range(3, 6):
        for _ in range(12):
            unary = {(i,): rand.randrange(d) for i in range(d)}
            binary = {p: rand.randrange(d) for p in product(range(d), repeat=2)}
            # Naming all values ensures reachability; the one-leaf two-state
            # census above is a separate test.
            gens = tree_frame_types(d, [(1, unary), (2, binary)], list(range(d)))
            infos = bad_and_f(gens, compose)
            more["LG" if not infos else "nonLG_notF" if any(c is not None for _, c, _ in infos.values()) else "nonLG_F"] += 1
            more["rotations"] += test_rotations(gens, compose, infos)
    print("random onto unary/binary trees, d=3..5 (seed 20261209):", dict(more))
    print("onto two-state signatures (one unary, one binary, one/two leaves):", total,
          "; non-LG:", nbad, "; exact T agreement")

@cache
def W(n):
    if n == 0:
        return {"u"}
    A = W(n-1)
    return {"b" + x + y + "b" for x in A for y in A} | {"c" + x + "c" for x in A}

def violation(L, typ):
    dist = defaultdict(set)
    for w in L:
        for i in range(len(w)+1):
            for j in range(i, len(w)+1):
                dist[w[i:j]].add((w[:i], w[j:]))
    seen = {}
    for x, dd in dist.items():
        for p in dd:
            key = typ(x), p
            if key in seen and dist[seen[key]] != dd:
                return seen[key], x, p
            seen[key] = x
    return None

def brandt(a, b):
    if a == 0 or b == 0 or a[1] != b[0]:
        return 0
    return (a[0], b[1])

def test_codes():
    small = [(0, 1), (1, 0)]
    info = bad_and_f(small, brandt)
    assert all(c is None for _, c, _ in info.values())
    print("two-letter Brandt F roots:", {str(e): r for e, (r, _, _) in info.items()},
          "; rotations:", test_rotations(small, brandt, info))
    # Alphabet a,b,c,d, each a/c is 12 and each b/d is 21.
    table = {a: t for a, t in zip("abcd", [(0, 1), (1, 0), (0, 1), (1, 0)])}
    assert bad_and_f(list(table.values()), brandt)[(0,0)][1] is not None
    def h(w):
        return evaluate(table, brandt, w) if w else "fresh_identity"
    code = {"u": "ab", "b": "cb", "c": "db"}
    for n in range(1, 4):
        base = W(n)
        L = {"".join(code[c] for c in w) for w in base}
        D = {w for w in L if h(w) == 0}
        assert len(L - D) == 1
        assert violation(L, lambda _: 0) is None
        assert violation(D, h) is None
        t = next(iter(L-D))
        assert len(t) == 2*(3*2**n-2)
        # Small output fibres plus a forced expensive datum, in U1.
        L2 = base | {"d"}
        D2 = {w for w in base if "c" in w} | {"d"}
        h2 = lambda w: 0 if "c" in w else 1 if w else "fresh_identity"
        assert violation(L2, h2) is None and violation(D2, h2) is None
        assert len(L2-D2) == 1 and min(map(len, L2)) == 1
        assert all(min(len(w) for w in Y if h2(w)==0)==2*n+1 for Y in (L2,D2))
        print(f"n={n}: Brandt coded |L|={len(L)}, excluded={len(t)}; U1 short minima=1,{2*n+1}")
    assert violation({"ab","ac","db"}, lambda _:0) is not None
    three = dict(a=(0, 1), b=(1, 0), c=(0, 1))
    for n in range(1, 4):
        code = dict(u="ab", b="cb", c="bb")
        L = {"".join(code[c] for c in w) for w in W(n)}
        Z = {w for w in L if evaluate(three, brandt, w) == 0}
        assert len(L-Z) == 1
        assert violation(L, lambda _:0) is None
        assert violation(Z, lambda w:evaluate(three, brandt, w) if w else "id") is None
    print("three-letter Brandt, ambiguous filler: all n=1..3 checks pass")
    diag = dict(d=(0, 0), x=(0, 1), y=(1, 0))
    for n in range(1, 4):
        code = dict(u="dd", b="xy", c="yy")
        L = {"".join(code[c] for c in w) for w in W(n)}
        Z = {w for w in L if evaluate(diag, brandt, w) == 0}
        assert len(L-Z) == 1
        assert violation(L, lambda _:0) is None
        assert violation(Z, lambda w:evaluate(diag, brandt, w) if w else "id") is None
    print("three-letter Brandt, diagonal generator: all n=1..3 checks pass")
    print("positive control: ordinary missing rectangle detected")

if __name__ == "__main__":
    test_strings()
    test_trees()
    test_codes()
