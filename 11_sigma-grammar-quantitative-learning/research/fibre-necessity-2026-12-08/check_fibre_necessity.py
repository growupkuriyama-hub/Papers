"""Finite falsification checks, not proofs, for the fibre continuation."""
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import product


def primitive(w):
    return all(w != w[:d] * (len(w) // d)
               for d in range(1, len(w)) if len(w) % d == 0)


def codes(x, y, t):
    h = 2 + (len(y) + len(x) - 1) // len(x)
    a, b = x * h + y, y + x * h
    assert primitive(a) and len(a) == len(b) and a != b
    k, d = len(t) + 8, len(a)
    m = b + k * a + b
    tags = (a + a, a + b, b + a)
    C = tuple(m + tag + mid + tag for tag, mid in
              zip(tags, (a * len(t), a * len(t), t * d)))
    r = len(m) + 2 * d
    assert len({len(c) for c in C}) == 1
    assert len({c[:r + 1] for c in C}) == len({c[r:] for c in C}) == 3
    return C, a * k, d


def positions(text, mark):
    return [i for i in range(len(text) - len(mark) + 1) if text.startswith(mark, i)]


def test_markers():
    words = ["".join(x) for d in range(1, 4) for x in product("ab", repeat=d)]
    points = 0
    for x, y, t in product(words, words, ("a", "b", "ab", "ba", "aba")):
        if x + y == y + x:
            continue
        C, mark, offset = codes(x, y, t)
        for triple in product(C, repeat=3):
            assert positions("".join(triple), mark) == [
                offset + k * len(C[0]) for k in range(3)]
        points += 1
    print("guarded markers:", points, "triples of input words;",
          points * 27, "concatenations, all occurrence starts verified")
    C, mark, offset = codes("ab", "ba", "ab")
    block = C[0]
    bad = block[:offset] + block[offset:offset+len(mark)] + mark[:offset] + block[offset+len(mark)+offset:]
    assert len(positions(bad, mark)) >= 2
    print("positive control: replacing one guard with a marker block exposes an extra occurrence")


def distributions_violation(lang, typ):
    dist = defaultdict(set)
    for w in lang:
        for i in range(len(w) + 1):
            for j in range(i + 1, len(w) + 1):
                dist[w[i:j]].add((w[:i], w[j:]))
    seen = {}
    for x, contexts in dist.items():
        for pair in contexts:
            key = (typ(x), pair)
            if key in seen and dist[seen[key]] != contexts:
                return (seen[key], x, pair)
            seen[key] = x
    return None


@cache
def W(n):
    if n == 0:
        return ("0",)
    A = W(n - 1)
    return tuple("1" + x + y + "1" for x in A for y in A) + tuple("2" + x + "2" for x in A)


def test_languages():
    for x, y, z, alph in (
        ("a", "b", "c", dict(a=1, b=1, c=0)),
        ("ab", "cb", "bb", dict(a=(0, 1), b=(1, 0), c=(0, 1))),
        ("dd", "ab", "bb", dict(d=(0, 0), a=(0, 1), b=(1, 0))),
    ):
        C, _, _ = codes(x, y, z)
        def multiply(a, b):
            if a == 0 or b == 0:
                return 0
            if a == 1:
                return b
            if b == 1:
                return a
            return 0 if a[1] != b[0] else (a[0], b[1])
        @cache
        def typ(w):
            v = alph[w[0]]
            for a in w[1:]:
                v = multiply(v, alph[a])
            return v
        assert typ(C[0]) == typ(C[1]) != typ(C[2]) == 0
        # The markers are deliberately long. Check whole distributions at n=1,
        # and include n=2 for the smallest code to keep resource use modest.
        for n in ((1, 2) if (x, y) == ("a", "b") else (1,)):
            L = {"".join(C[int(a)] for a in w) for w in W(n)}
            F = {w for w in L if typ(w) == 0}
            assert len(L-F) == 1 and len(next(iter(L-F))) == len(C[0])*(3*2**n-2)
            assert distributions_violation(L, lambda _: 0) is None
            assert distributions_violation(F, typ) is None
    print("exact factor distributions: three fixed typings, n=1, and n=2 in the smallest code")


def shortest(gens, mul):
    seen, queue = {}, deque((v, (i,)) for i, v in enumerate(gens))
    while queue:
        v, w = queue.popleft()
        if v in seen:
            continue
        seen[v] = w
        queue.extend((mul(v, z), w+(i,)) for i, z in enumerate(gens))
    return seen


def commutative_fibre(gens, mul, e, w):
    root = next(w[:d] for d in range(1, len(w) + 1)
                if len(w) % d == 0 and w[:d] * (len(w) // d) == w)
    seen, queue = set(), deque((g, (1 % len(root)) if i == root[0] else -1)
                               for i, g in enumerate(gens))
    while queue:
        x, p = queue.popleft()
        if (x, p) in seen:
            continue
        seen.add((x, p))
        if x == e and p != 0:
            return False
        queue.extend((mul(x, g), (p + 1) % len(root) if p >= 0 and i == root[p] else -1)
                     for i, g in enumerate(gens))
    return True


def test_rees():
    count = Counter()
    for m, n, order in product((1, 2), (1, 2), (1, 2)):
        vals = range(-1, order)
        for vals_p in product(vals, repeat=m*n):
            P = {(j, i): vals_p[j*m+i] for i in range(m) for j in range(n)}
            if any(all(P[j, i] == -1 for j in range(n)) for i in range(m)) or any(
                   all(P[j, i] == -1 for i in range(m)) for j in range(n)):
                continue
            nonzero = list(product(range(m), range(order), range(n)))
            def mul(x, y):
                if x is None or y is None or P[x[2], y[0]] == -1:
                    return None
                return (x[0], (x[1]+P[x[2], y[0]]+y[1])%order, y[2])
            for mask in range(1 << len(nonzero)):
                raw = [x for k, x in enumerate(nonzero) if mask >> k & 1]
                if not raw:
                    continue
                for dup, addzero in product((False, True), repeat=2):
                    gens = raw + ([raw[0]] if dup else []) + ([None] if addzero else [])
                    images = shortest(gens, mul)
                    if len(images) != len(nonzero) + 1:
                        continue
                    nonletters = [x for x in gens if x is not None]
                    cycle = all(sum(P[a[2], b[0]] != -1 for b in nonletters) == 1
                                for a in nonletters)
                    F = all(commutative_fibre(gens, mul, e, w) for e, w in images.items()
                            if e is not None and mul(e, e) == e)
                    assert F == cycle
                    if F:
                        assert all(sum(P[j, i] != -1 for i in range(m)) == 1 for j in range(n))
                        assert all(sum(P[j, i] != -1 for j in range(n)) == 1 for i in range(m))
                    count[(order, F)] += 1
    print("onto Rees typings: (group order, F) -> counts", dict(sorted(count.items())))


def test_decoration():
    # Two copies of C_2: top group and an ideal group. The group coordinate
    # retains parity, and the Boolean coordinate is membership in the top.
    def family(unit_value, L):
        vals = dict(a=(1, unit_value), b=(0, 0), c=(0, 1), d=(0, 0))
        def typ(w):
            return (int(all(vals[x][0] for x in w)), sum(vals[x][1] for x in w) % 2)
        assert distributions_violation(L, typ) is None
        d = 2 if unit_value else 1
        slices = defaultdict(set)
        for word in L:
            for l, r in product(range(d), repeat=2):
                if len(word) <= l+r or (len(word)-l-r) % d:
                    continue
                raw = word[l:len(word)-r]
                for g in range(2):
                    start, tokens = g, []
                    for i in range(0, len(raw), d):
                        B = raw[i:i+d]
                        tokens.append((g, B))
                        g ^= typ(B)[1]
                    slices[(word[:l], word[len(word)-r:], start, g)].add(tuple(tokens))
        def atom(tokens):
            g = tokens[0][0]
            return g if all(a == "a"*d and h == g for h, a in tokens) else -1
        for D in slices.values():
            assert distributions_violation(D, atom) is None
        return len(slices)
    # Positive control: it is wrong just to identify all nonunit types.
    L = {"ab", "ac", "db"}
    assert distributions_violation(L, lambda w: int(set(w) == {"a"})) is not None
    n = family(0, L)
    L = {"".join(w) for w in product("abc", repeat=4)
         if (w.count("a") + w.count("c")) % 2 == 0}
    n += family(1, L)
    print("group-ideal decoration: all factor comparisons pass in", n,
          "nonempty slices; direct coarsening fails as intended")


if __name__ == "__main__":
    test_markers()
    test_languages()
    test_rees()
    test_decoration()
