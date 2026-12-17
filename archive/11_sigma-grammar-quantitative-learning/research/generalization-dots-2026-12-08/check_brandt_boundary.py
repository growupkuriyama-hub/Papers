"""Finite hostile checks for the Brandt lower-bound synchronization."""
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

entry = run_path(str(Path(__file__).with_name("check_fibres.py")))
W, violation = (entry[k] for k in ("W", "violation"))
ID = (0, 1, 2)


def multiply(left, right):
    if left is None or right is None or left[2] != right[0]:
        return None
    return left[0], tuple(left[1][i] for i in right[1]), right[2]


def shortest_return(edges, p, first):
    i, j = edges[first]
    assert i == p
    queue, seen = deque([(j, first)]), {j}
    while queue:
        v, w = queue.popleft()
        if v == p:
            return w
        for a, (tail, head) in edges.items():
            if tail == v and head not in seen:
                queue.append((head, w + a))
                seen.add(head)
    return None


def code_of(edges, p, A, B):
    r = 0
    if max(map(len, (A, B))) >= 3:
        x = (A if len(A) >= 3 else B)[1]
        assert p not in edges[x]
        U, V = A + B, B + A
        Z, r, case = x * len(U), 1, "long"
    elif len(A) == len(B) == 2:
        U, V, Z, case = A, B, 2 * A[-1], "two length two"
    elif len(A) != len(B):
        d, pair = (A, B) if len(A) == 1 else (B, A)
        U, V, Z, case = d * 2, pair, pair[-1] * 2, "loop and length two"
    else:
        x = next((a for a, (i, j) in edges.items() if i != j), "#")
        U, V, Z, case = A, B, x, "two loops"
    return dict(u=U, b=V, c=Z), r, case


def check_alignment(code, r, width):
    """Check the criterion on arbitrary concatenations, not just W_n."""
    d = len(code["u"])
    assert len({len(v) for v in code.values()}) == 1
    assert len({v[: r + 1] for v in code.values()}) == 3
    assert len({v[r:] for v in code.values()}) == 3
    positions, mixed = defaultdict(set), set()
    for w in product(code, repeat=width):
        raw = "".join(code[a] for a in w)
        for i in range(len(raw)):
            for j in range(i + 1, len(raw) + 1):
                x = raw[i:j]
                positions[x].add(i % d)
                if len({w[k] for k in range(width) if i <= k*d+r < j}) > 1:
                    mixed.add(x)
    return next((x for x in sorted(mixed) if len(positions[x]) != 1), None)


def check_languages(code, edges, depths, nonabelian=False):
    # Vary the group labels independently from the word-based phase test.
    components = ((1, 0, 2), (1, 2, 0), ID) if nonabelian else (ID,)
    values = {a: (i, components[k % len(components)], j)
              for k, (a, (i, j)) in enumerate(edges.items())}
    values["#"] = None

    @cache
    def typ(w):
        if not w:
            return "fresh identity"
        result = values[w[0]]
        for a in w[1:]:
            result = multiply(result, values[a])
        return result

    for n in depths:
        L = {"".join(code[a] for a in w) for w in W(n)}
        B = {w for w in L if typ(w) is None}
        assert len(L) == len(W(n)) and len(L - B) == 1
        assert len(next(iter(L - B))) == len(code["u"]) * (3 * 2**n - 2)
        assert violation(L, lambda _: 0) is None
        assert violation(B, typ) is None


def exhaustive_three():
    vertices = range(3)
    universe = dict(zip("abcdefghi", product(vertices, repeat=2)))
    stats = Counter()
    sampled = {}
    cache_codes = set()
    for mask in range(1 << len(universe)):
        edges = {a: edge for k, (a, edge) in enumerate(universe.items()) if mask >> k & 1}
        returns = {(p, a): shortest_return(edges, p, a)
                   for p in vertices for a, (i, _) in edges.items() if i == p}
        # Check strong connectivity (including vertices with no departures).
        for start in vertices:
            reach = {start}
            for _ in vertices:
                reach |= {j for i, j in edges.values() if i in reach}
            if len(reach) != len(vertices):
                break
        else:
            stats["strong graphs"] += 1
            for p in vertices:
                for a, b in combinations((a for a, (i, _) in edges.items() if i == p), 2):
                    A, B = returns[p, a], returns[p, b]
                    code, r, case = code_of(edges, p, A, B)
                    stats["branching pairs"] += 1
                    stats[case] += 1
                    key = tuple(code.values()), r
                    if key not in cache_codes:
                        cache_codes.add(key)
                        assert check_alignment(code, r, 3) is None, (edges, code)
                    if case != "two loops":
                        sampled.setdefault((case, len(A), len(B), len(set(A) & set(B))), (code, edges))
    stats["distinct codes"] = len(cache_codes)
    for code, edges in sampled.values():
        check_languages(code, edges, range(1, 4), nonabelian=True)
    print("three vertices, all simple edge subsets:", dict(stats))
    print("structurally distinct cases checked through n=3:", len(sampled))


if __name__ == "__main__":
    exhaustive_three()
    # Four vertices, unequal first returns sharing a suffix; no zero letter used.
    edges = dict(a=(0, 1), b=(0, 2), x=(1, 3), y=(3, 0), w=(2, 1), z=(1, 0))
    # Test actual first-return words (the fixed encoder can use these longer choices).
    code, r, _ = code_of(edges, 0, "axy", "bwxy")
    assert check_alignment(code, r, 3) is None
    check_languages(code, edges, range(1, 4), nonabelian=True)
    # Extra loop duplicates for the two-loops case; zero-letter m=1 case.
    for edges in (dict(a=(0, 0), b=(0, 0)),
                  dict(a=(0, 0), b=(0, 0), x=(1, 0), y=(0, 1))):
        code, _, _ = code_of(edges, 0, "a", "b")
        check_languages(code, edges, range(1, 4), nonabelian=True)
    print("unequal shared returns, parallel loops, and one vertex: n=1..3 pass")
    # Positive control: distinct prefixes and suffixes at the cut offset
    # do not suffice; an interior mixed factor can still occur at two phases.
    bad_code = dict(u="aaa", b="aba", c="bab")
    bad = check_alignment(bad_code, 1, 3)
    assert bad is not None
    print("positive control, mixed factor without a unique phase:", repr(bad))
