"""Finite diagnostics. Use Python 3.10 or later with assertions enabled."""
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
from functools import lru_cache
import re

if not __debug__:
    raise SystemExit("Enable assertions.")


def word_family(n):
    # Section 7 family W_n; l, b, B, c, C stand for a, ⌊, ⌋, ⌈, ⌉.
    words = {"l"}
    for _ in range(n):
        words = ({"b" + x + y + "B" for x in words for y in words}
                 | {"c" + x + "C" for x in words})
    return words


def shared_cuts(words):
    """All common contexts of distinct words. No parser or token information."""
    def common(x, y):
        return next((i for i, (a, b) in enumerate(zip(x, y)) if a != b),
                    min(len(x), len(y)))
    for x, y in combinations(sorted(words), 2):
        right = common(x[::-1], y[::-1])
        for i in range(common(x, y) + 1):
            for j in range(min(right, min(len(x), len(y)) - i) + 1):
                yield x[i:len(x)-j], y[i:len(y)-j]


def check_sub1(words):
    @lru_cache(maxsize=4096)
    def contexts(x):
        c = set()
        for w in words:
            i = w.find(x)
            while i != -1:
                c.add((w[:i], w[i+len(x):]))
                i = w.find(x, i+1)
        return c
    total = 0
    for x, y in shared_cuts(words):
        assert min(len(x), len(y)) >= 2
        assert contexts(x) == contexts(y), (x, y)
        total += 1
    contexts.cache_clear()
    return total


def check_code():
    print("Source shared cuts at level 3", check_sub1(word_family(3)))
    left = right = ""  # exterior words occur only in research/regular-tests-2026-12-24
    for x, y in [("aaa", "b"), ("a", "bab"), ("aab", "a")]:
        a, b = x+y, y+x
        d = len(a)
        h = (len(left)+len(right))//d + 1
        r = 2*h+12
        code = {}
        for s, tag in zip("lbBcC", product((a, b), repeat=3)):
            t = "".join(tag)
            mid = "#"*(d*h) if s == "c" else a*h
            code[s] = b+a*r+b+t+mid+t
        words = {left+"".join(code[c] for c in w)+right for w in word_family(2)}
        assert len(words) == 6
        for w in words:
            starts = {i for i in range(len(w)) if w.startswith(a*r+b, i)}
            step = len(code["l"])
            assert starts == set(range(len(left)+d, len(w)-len(right), step))
        unmarked = [x for x in words if "#" not in x[len(left):len(x)-len(right)]]
        assert len(unmarked) == 1 and len(unmarked[0]) == len(left)+len(right)+10*step
        print("All encoded shared cuts", a, b, check_sub1(words))


def check_actions():
    """Check transformations directly against the pair graph and the fibre test."""
    total = failures = 0
    for n in (2, 3):
        states = tuple(range(n))
        actions = list(product(states, repeat=n))

        def mul(x, y):
            return tuple(y[i] for i in x)

        for letters in product(actions, repeat=2):
            paths = {}
            frontier = [(x, s) for x, s in zip(letters, "ab")]
            for x, w in frontier:
                if x in paths:
                    continue
                paths[x] = w
                frontier.extend((mul(x, y), w+c) for y, c in zip(letters, "ab"))
            rank = min(len(set(x)) for x in paths)
            bad = False
            for e, w in paths.items():
                if mul(e, e) != e:
                    continue
                lower = [k for k in paths if k != e and mul(k, k) == k
                         and mul(e, k) == mul(k, e) == k]
                assert bool(lower) == (len(set(e)) > rank)
                if not lower:
                    continue
                # Enumerate residuals of the language of positive powers of the root.
                root = next(w[:i] for i in range(1, len(w)+1) if w[:i]*(len(w)//i) == w)
                todo, seen = [(states, 0)], set()
                for u, j in todo:
                    if (u, j) in seen:
                        continue
                    seen.add((u, j))
                    for y, c in zip(letters, "ab"):
                        v = mul(u, y)
                        k = (j+1) % len(root) if j >= 0 and c == root[j] else -1
                        bad |= v == e and k != 0
                        todo.append((v, k))
            # Use the full transformation closure for reachability on pairs.
            branch = False
            for i, j in combinations(states, 2):
                if not any(w[i] == w[j] for w in paths):
                    continue
                branch |= all(any(w[c[i]] == i and w[c[j]] == j
                                  for w in [states, *paths]) for c in letters)
            assert branch == bad
            total += 1
            failures += int(bad)
    print("Binary transformation lists", total, "failing", failures)


def check_return():
    """Check closure inside a triangle for every two-state transformation."""
    ts = list(product(range(2), repeat=2))
    def mul(x, y):
        return tuple(y[i] for i in x)
    count = 0
    for e in ts:
        if mul(e, e) != e:
            continue
        for m in range(1, 1 << len(ts)):
            d = {x for i, x in enumerate(ts) if m & (1 << i)}
            products = {mul(x, y) for x, y in product(d | {e}, repeat=2)
                        if x in d or y in d}
            if not products <= d:
                continue
            for y in d:
                k = mul(mul(e, y), e)
                k = mul(k, k)
                assert k in d and mul(k, k) == mul(e, k) == mul(k, e) == k
                count += 1
    print("Idempotent returns in closed colour sets", count)


def check_repeated_records():
    """Lemma 6.6, finite algebra after the word-commutation argument.

    Check every labelled semigroup of order at most three and all
    records satisfying the displayed closure conditions, even those
    not realized by a parse. TC is used only via the necessary condition
    that a strictly lower idempotent belongs to the minimal ideal.
    """
    from math import factorial
    tables = eligible = returns = 0
    for n in range(1, 4):
        S = range(n)
        for table in product(S, repeat=n*n):
            def mul(a, b):
                return table[n*a+b]

            if any(mul(mul(a, b), c) != mul(a, mul(b, c))
                   for a, b, c in product(S, repeat=3)):
                continue
            tables += 1
            ideals = [{mul(mul(a, x), b) for a, b in product(S, repeat=2)}
                      for x in S]
            J = set.intersection(*ideals)
            assert J
            idem = {x for x in S if mul(x, x) == x}
            if any(a != b and mul(a, b) == mul(b, a) == b
                   for a, b in product(idem, idem - J)):
                continue
            eligible += 1

            def omega(a):
                v = a
                for _ in range(factorial(n)-1):
                    v = mul(v, a)
                return v

            for p, y, alt in product(S, repeat=3):
                if mul(p, y) != p:
                    continue
                for mask in range(1, 1 << n):
                    F = {x for x in S if mask & (1 << x)}
                    if p in F or mul(p, alt) not in F:
                        continue
                    if any(mul(x, a) not in F for x in F for a in (y, alt)):
                        continue
                    g = omega(y)
                    lower = omega(mul(mul(g, alt), g))
                    assert g in idem - J and lower in idem & J
                    assert mul(g, lower) == mul(lower, g) == lower
                    assert mul(p, g) == p and mul(p, lower) in F & J
                    returns += 1
    assert returns > 0
    print("Cut records: semigroups, eligible tables, returns", tables, eligible, returns)


def check_four_edge_paths():
    """Check the induced-subgraph count and the 2,4,1,3 exchange separately."""
    graphs = paths = 0
    for n in range(5, 7):
        vertices = range(n)
        edges = list(combinations(vertices, 2))
        for mask in range(1 << len(edges)):
            graph = {e for i, e in enumerate(edges) if mask & (1 << i)}
            longest = [0]*n
            for i, j in edges:
                if (i, j) in graph:
                    longest[j] = max(longest[j], longest[i]+1)
                    assert longest[i] < longest[j]
            P = [p for p in combinations(vertices, 5)
                 if all(e in graph for e in zip(p, p[1:]))]
            assert bool(P) == (max(longest) >= 4)
            graphs += 1
            paths += len(P)
    print("Forward graphs and four-edge paths", graphs, paths)

    order = (2, 4, 1, 3)
    assert all(abs(i-j) > 1 for i, j in zip(order, order[1:]))
    records = {}
    cases = swaps = 0
    for p in combinations(range(10), 5):
        # Variable-length edge labels, with a fixed exterior per endpoint pair.
        words = [format(10*p[k-1]+p[k], "b") for k in order]
        pieces = ["u"*p[0]+"z", *words, "v"*(9-p[4])]
        word = "".join(pieces)
        delta = p[4]-p[0]
        for j, k in enumerate(order, 1):
            skip = max(1, k-1)
            assert skip in (k-1, k) and 0 < skip < 4
            rest = p[:skip] + p[skip+1:]
            left = sum(map(len, pieces[:j]))
            right = left + len(pieces[j])
            # A fringe may consume the exterior but no other whole label.
            for a in range(len(pieces[j-1]) + (j == 1)):
                for b in range(len(pieces[j+1]) + (j == 4)):
                    fragment = word[left-a:right+b]
                    key = (k, rest, a, b)
                    cases += 1
                    for donor, label, span in records.get(key, ()):
                        assert word[:left-a]+donor+word[right+b:] == (
                            word[:left]+label+word[right:])
                        changed = delta - (p[k]-p[k-1]) + span
                        assert 0 < changed <= 2*delta and changed != delta
                        swaps += 1
                    records.setdefault(key, []).append(
                        (fragment, pieces[j], p[k]-p[k-1]))
    assert swaps
    print("Path records and single-label exchanges", cases, swaps)


def check_four():
    """Try every interval with two marks, including cuts in the exteriors."""
    words = ("", "a", "bb", "aba", "baaa")
    store = {}
    cases = swaps = 0
    for ds in product(range(1, 5), repeat=4):
        total = sum(ds)
        pieces = ["p"*(total % 3), *(words[x] for x in ds), "s"*(total % 4)]
        full = "".join(pieces)
        edges = [sum(map(len, pieces[:j])) for j in range(7)]
        marks = edges[1:5]

        def cut(k):
            if k in edges:
                return ("edge", edges.index(k))
            j = max(t for t, z in enumerate(edges) if z < k)
            return (j, k-edges[j])

        for a in range(len(full)):
            for b in range(a+1, len(full)+1):
                inside = [j for j, pos in enumerate(marks) if a <= pos < b]
                if len(inside) != 2:
                    continue
                cases += 1
                i, j = inside
                opp = (i+2) % 4
                assert a <= marks[i] and edges[i+2] <= b
                assert edges[opp+2] <= a or b <= marks[opp]
                key = total, i, ds[i-1], ds[j], cut(a), cut(b)
                prev = store.setdefault(key, [])
                for val, fragment in prev:
                    altered = ds[:i]+(val,)+ds[i+1:]
                    assert full[:a]+fragment+full[b:] == (
                        pieces[0]+"".join(words[t] for t in altered)+pieces[-1])
                    assert sum(altered)-total == val-ds[i]
                    swaps += 1
                prev.append((ds[i], full[a:b]))
    print("Four words, two-mark intervals and matching exchanges", cases, swaps)


def check_sandwich():
    from math import factorial
    count = 0
    for n in (2, 3):
        ts = list(product(range(n), repeat=n))
        def mul(x, y):
            return tuple(y[i] for i in x)
        for e, y in product(ts, repeat=2):
            if mul(e, e) != e:
                continue
            k, v, m = tuple(range(n)), mul(mul(e, y), e), factorial(len(ts))
            while m:
                if m % 2:
                    k = mul(k, v)
                v, m = mul(v, v), m//2
            assert k == mul(k, k) == mul(k, e) == mul(e, k)
            count += 1
    print("Sandwich powers on two and three states", count)


def check_binary_splits():
    """Compare (D) expansions at fan-out one, before applying any links.

    Use uppercase for names, lowercase for emitted letters. A single
    unchanged name represents the zero-step simulation of an identity.
    """
    @lru_cache(None)
    def binary(w):
        forms = {(w.upper(),)}
        if len(w) == 1:
            forms.add((w,))
        for i in range(1, len(w)):
            forms.update(x + y for x in binary(w[:i]) for y in binary(w[i:]))
        return forms

    @lru_cache(None)
    def uncapped(w):
        if not w:
            return {()}
        forms = {(w[0],) + tail for tail in uncapped(w[1:])}
        for k in range(1, len(w) + 1):
            forms.update((w[:k].upper(),) + tail for tail in uncapped(w[k:]))
        return forms

    words = forms = 0
    for length in range(1, 7):
        for letters in product("ab", repeat=length):
            w = "".join(letters)
            assert binary(w) == uncapped(w), w
            words += 1
            forms += len(binary(w))
    print("Fan-out one: heads and matching expansions", words, forms)


def alignment():
    base = Path(__file__).resolve().parents[1]
    def source(jp):
        path = base / "japanese" if jp else base
        main = path / ("main_JP.tex" if jp else "main.tex")
        return re.sub(r"\\input\{([^}]+)\}",
                      lambda m: (path / (m[1]+".tex")).read_text(), main.read_text())
    a, b = map(source, (False, True))
    for token in ("label", "bibitem"):
        seq = lambda s: re.findall(r"\\"+token+r"\{([^}]+)\}", s)
        assert seq(a) == seq(b) and len(seq(a)) == len(set(seq(a)))
        print(token, len(seq(a)))
    def displays(s):
        raw = re.findall(r"\\\[(.*?)\\\]|\\begin\{equation\}(.*?)\\end\{equation\}", s, re.S)
        return [re.sub(r"\s+", "", re.sub(r"\\text\{(?:[^{}]|\{[^{}]*\})+\}", "TEXT", x+y)).rstrip(".,").replace(r".\tag", r"\tag").replace(r".\end{split}", r"\end{split}")
                for x, y in raw]
    assert displays(a) == displays(b), [(x,y) for x,y in zip(displays(a), displays(b)) if x != y]
    print("Aligned displays", len(displays(a)))
    for s in (a,b):
        labels = set(re.findall(r"\\label\{([^}]+)\}", s))
        assert set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", s)) <= labels
        assert sorted(re.findall(r"\\begin\{([^}]+)\}", s)) == sorted(
            re.findall(r"\\end\{([^}]+)\}", s))


if __name__ == "__main__":
    alignment()
    check_binary_splits()
    check_actions()
    check_return()  # original proof, retained for comparison
    check_sandwich()
    check_repeated_records()
    check_four()  # former crossing proof
    check_four_edge_paths()
    check_code()
