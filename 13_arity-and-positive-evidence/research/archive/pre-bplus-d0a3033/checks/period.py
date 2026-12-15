"""Finite diagnostics for the crossing argument in Paper 13, Section 5."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, factorial

if not __debug__:
    raise SystemExit("Enable assertions.")


def paths():
    # All two-colour forward graphs up to six vertices. For m=1 the
    # threshold r is 5. Check the triples directly, not via a chosen path.
    cases = 0
    for n in range(1, 7):
        edges = tuple(combinations(range(n), 2))
        for colours in product(range(2), repeat=len(edges)):
            edge = dict(zip(edges, colours))
            heights = [[0, 0] for _ in range(n)]
            for j in range(n):
                for i in range(j):
                    c = edge[i, j]
                    heights[j][c] = max(heights[j][c], heights[i][c]+1)
            assert len(set(map(tuple, heights))) == n
            if n >= 5:
                triples = [(i, j, k) for i, j, k in combinations(range(n), 3)
                           if edge[i, j] == edge[j, k]]
                for subset in combinations(range(n), 5):
                    assert any(set(t) <= set(subset) for t in triples)
                count = Counter((i, k) for i, j, k in triples)
                assert max(count.values())*comb(n, 2)*comb(5, 3) >= comb(n, 3)
            cases += 1
    print("Ordered colourings", cases)


def sandwiches():
    # Use actual products, including noncommuting functions. Powers of
    # transformations on n states stabilize on cycles at exponent n!.
    cases = smaller = 0
    for n in (2, 3):
        actions = tuple(product(range(n), repeat=n))
        identity, m = tuple(range(n)), factorial(n)

        def mul(x, y):
            return tuple(y[i] for i in x)

        def run(seq):
            v = identity
            for a in seq:
                v = mul(v, a)
            return v

        for x, y in product(actions, repeat=2):
            k = run([x]*m)
            assert mul(k, k) == k
            p = run([k]+[y, k]*m)
            assert p == mul(k, p) == mul(p, k) == mul(p, p)
            assert run([x]*(m*(2*m+1))) == k
            assert run(([x]*m+[y]+[x]*m)*m) == p
            smaller += p != k
            cases += 1
    assert 0 < smaller < cases
    print("Products, including strict descents", cases, smaller)


def crosses():
    # Distances are intentionally not word lengths. Include empty gaps,
    # coinciding indices, and z overlapping itself as a string.
    cuts = swaps = 0
    D = 29
    x = (1, 3, 7, 18, 28)
    for z in ("a", "aba"):
        X = [z+t for t in ("", "b", "aa", "abab", "aba")]
        Y = [z+t for t in ("bba", "aa", "", "a", "bab")]
        for pre, post in (("", ""), ("cb", "baba")):
            seen = defaultdict(list)
            for i, j in product(range(len(x)), repeat=2):
                pieces = [X[i], X[j], Y[i], Y[j]]
                labels = [i, j, i, j]
                marks = [len(pre)+sum(map(len, pieces[:k])) for k in range(4)]
                word = pre+"".join(pieces)+z+post
                for a, b in combinations(range(len(word)+1), 2):
                    inside = [k for k, u in enumerate(marks) if a <= u < b]
                    if len(inside) != 2:
                        continue
                    cuts += 1
                    k = inside[0]
                    mate = (k+2) % 4
                    start, end = marks[k], marks[k]+len(pieces[k])
                    assert a <= start < end <= b
                    assert b <= marks[mate] or marks[mate]+len(pieces[mate]) <= a
                    key = k, labels[k+1], start-a, b-end
                    for v, fragment in seen[key]:
                        if v == labels[k]:
                            continue
                        ids = labels.copy()
                        ids[k] = v
                        altered = [X[ids[0]], X[ids[1]], Y[ids[2]], Y[ids[3]]]
                        got = word[:a]+fragment+word[b:]
                        assert got == pre+"".join(altered)+z+post
                        # Simulate the replacements with the shared z.
                        tail = got[len(pre):]
                        powers = 0
                        for slot, (idx, piece) in enumerate(zip(ids, altered)):
                            assert tail.startswith(piece+z)
                            tail = tail[len(piece):]
                            powers += x[idx] if slot < 2 else D-x[idx]
                        assert tail == z+post and 0 < powers < 3*D and powers != 2*D
                        swaps += 1
                    seen[key].append((labels[k], word[a:b]))
    assert swaps > 0
    print("Two-mark intervals and changes of one index", cuts, swaps)


if __name__ == "__main__":
    paths()
    sandwiches()
    crosses()
