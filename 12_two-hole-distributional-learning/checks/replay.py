"""Finite checks for the paper. Run with Python 3.10+ and assertions on."""
from collections import Counter
from itertools import combinations, product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O")


def words(n):
    return map("".join, product("ab", repeat=n))


def transform(w):
    """A flip and a reset, acting from the left in reading order."""
    p, q = 0, 1
    for letter in w:
        p, q = (1-p, 1-q) if letter == "a" else (0, 0)
    return p, q


def pairs(z, typing):
    for i, j in combinations(range(1, len(z)-1), 2):
        if (z[i] == z[j] and typing(z[:i]) == typing(z[:j])
                and typing(z[i+1:]) == typing(z[j+1:])):
            yield i, j


def plug(frame, objects):
    assert len(frame) == len(objects)+1
    assert all(frame[1:-1]) and all(objects)
    return frame[0] + "".join(x+y for x, y in zip(objects, frame[1:]))


def prefix(w, u):
    return w == (u * (len(w)//len(u)+1))[:len(w)]


def local_checks():
    types = (lambda w: 0, frozenset, lambda w: len(w) % 2, transform)
    counts = []
    gaps = [x for n in range(4) for x in words(n)]
    assert transform("ab") != transform("ba")
    for typing in types:
        tests = 0
        for n in range(4, 9):
            for z in words(n):
                for i, j in pairs(z, typing):
                    p, a, u, q = z[:i], z[i], z[i:j], z[j+1:]
                    t0, t1 = (p, z[i+1:]), (z[:j], q)
                    assert plug(("", a, ""), t0) == plug(("", a, ""), t1) == z
                    low, high = p+a+q, p+u+u+a+q
                    for gap in gaps:
                        old = z+gap+z
                        # Recover test gaps by cutting the original, not by
                        # entering the two algebraic gap formulas.
                        new = []
                        for x, y in ((t1, t0), (t0, t1)):
                            frame = ("", old[len(x[0]):-len(x[1])], "")
                            assert plug(frame, x) == old
                            w = plug(frame, y)
                            assert typing(w) == typing(old)
                            assert Counter(w) == Counter(old)
                            new.append(w)
                        assert new == [low+gap+high, high+gap+low]
                        if not prefix(a+q+gap, u):
                            assert min(new) < old < max(new)
                        tests += 1
        assert tests
        counts.append(tests)
    print("Re-cut instances (constant, content, parity, transformations):", counts)


@lru_cache(None)
def step(w):
    """One decreasing guarded move for the binary trivial typing, c=5."""
    starts = {}
    for k in range(len(w)-4):
        starts.setdefault(w[k:k+5], []).append(k)
    for z, occurrences in starts.items():
        i, j = next(pairs(z, lambda x: 0))
        for a, b, c in combinations(occurrences, 3):
            if a+5 > b or b+5 > c:
                continue
            low, high = z[:i]+z[j:], z[:i]+z[i:j]+z[i:]
            for x, y in ((low, high), (high, low)):
                t = w[:a]+x+w[a+5:b]+y+w[b+5:]
                assert t[c:c+5] == z
                if t < w:
                    return t
    return w


@lru_cache(None)
def append(v, a):
    w = v+a
    assert step(v) == v
    while (x := step(w)) != w:
        short = reduce_word(x[:-1])+x[-1]
        assert short <= x < w
        w = short
    return w


def reduce_word(w):
    v = ""
    for letter in w:
        v = append(v, letter)
    return v


def table_checks():
    changed = total = 0
    for z in words(5):
        for x, y in product(("", "a", "b", "ab", "bba"), repeat=2):
            for copies in (1, 2, 4):
                w = (z+x+z+y+z)*copies
                result = reduce_word(w)
                assert result <= w and Counter(result) == Counter(w)
                assert step(result) == result and reduce_word(result) == result
                changed += result != w
                total += 1
    assert changed > 0
    print("Guarded table reductions:", total, "strict:", changed)


def dfs_frontier(lo, hi, j):
    if hi <= j:
        return [(lo, hi)]
    if j <= lo:
        return []
    mid = (lo+hi)//2
    return dfs_frontier(lo, mid, j) + dfs_frontier(mid, hi, j)


def traversal(nested, same_run, levels):
    """A full binary subtree with two components per node.

    Rules concatenate first components in child order and second
    components in forward or reverse order. Ordinary replacements
    introduce x and y. A surrounding language imposes #a=#c in the
    two-run case and #a=#b in the single-run case, with content typing.
    These are local cut fixtures, not assertions of global minimality.
    """
    n = 2**levels
    blocks = ("ab", "ab" if same_run else "cd")
    run = (0, 0 if same_run else 1)
    active = 1 if same_run else 2
    markers = ("x", "y")
    def accept(w):
        return w.count("a") == w.count("b" if same_run else "c")

    def frame(res):
        if same_run:
            return ("", blocks[0]*3+res[0]+blocks[0]+res[1]+blocks[0])
        return ("", blocks[0]*3+res[0]+blocks[0]+"#",
                blocks[1]*3+res[1]+blocks[1])

    original = plug(frame([b*n for b in blocks]), blocks[:active])
    assert accept(original)
    seen, repeats = {}, 0
    for cut in range(n+1):
        intervals = dfs_frontier(0, n, cut)
        assert len(intervals) <= 1+2*(levels+1)
        assert {p for lo, hi in intervals for p in range(lo, hi)} == set(range(cut))
        shortened, inserted, moved, residues = [], [], [0]*active, []
        for i, b in enumerate(blocks):
            slots = {lo: (hi, markers[i]) for lo, hi in intervals}
            pieces, j = [], 0
            while j < n:
                if j in slots:
                    j, y = slots[j]
                    pieces.append(y)
                else:
                    pieces.append(b)
                    j += 1
            if i and nested:
                pieces.reverse()
            raw = "".join(pieces)
            shortened.append(raw)
            inserted.append(raw.count(markers[i]))
            residue = ""
            for token in pieces:
                if token == b and residue.endswith(b):
                    moved[run[i]] += 1
                else:
                    residue += token
            assert residue
            residues.append(residue)
            assert len(raw) == (n-cut)*len(b) + inserted[-1]
        native = plug(frame(shortened), blocks[:active])
        powers = tuple(blocks[i]*(1+moved[i]) for i in range(active))
        compressed = plug(frame(residues), powers)
        assert accept(native) and accept(compressed)
        assert Counter(native) == Counter(compressed)
        # Identity on residues is sufficient for this fixture.
        key = tuple(zip(residues, inserted))
        if key in seen:
            earlier, previous, previous_word = seen[key]
            delta = [x-y for x, y in zip(previous, moved)]
            assert all(d > 0 for d in delta)
            assert sum(delta) == 2*(cut-earlier)
            u = tuple(blocks[i]*(1+delta[i]) for i in range(active))
            v = blocks[:active]
            assert tuple(map(frozenset, u)) == tuple(map(frozenset, v))
            compare = list(frame(residues))
            for i in range(active):
                compare[i+1] = blocks[i]*moved[i]+compare[i+1]
            assert plug(compare, u) == previous_word
            assert plug(compare, v) == compressed
            test = list(frame([b*n for b in blocks]))
            for i in range(active):
                assert test[i+1].startswith(blocks[i]*delta[i])
                test[i+1] = test[i+1][len(blocks[i])*delta[i]:]
            assert plug(test, u) == original
            new = plug(test, v)
            assert accept(new) and len(new) < len(original)
            assert frozenset(new) == frozenset(original)
            repeats += 1
        seen[key] = cut, moved[:], compressed
    return repeats


def phases():
    tests = 0
    for b in ("a", "ab", "abca", "abbabab"):
        w = b*10
        d = len(b)
        for lo, hi in combinations(range(len(w)+1), 2):
            a, z = (lo+d-1)//d, hi//d
            keep = w[lo:hi]
            if z > a:
                keep = w[lo:a*d]+b+w[z*d:hi]
            assert 0 < len(keep) <= 3*d
            assert hi-lo-len(keep) == max(0, z-a-1)*d
            tests += 1
    print("Off-phase and aligned stretches:", tests)


if __name__ == "__main__":
    local_checks()
    table_checks()
    phases()
    for nested, same in product((False, True), repeat=2):
        count = sum(traversal(nested, same, h) for h in range(2, 9))
        assert count > 0
        print("Nested" if nested else "Crossing", "one run" if same else "two runs",
              "repeated records tested:", count)
