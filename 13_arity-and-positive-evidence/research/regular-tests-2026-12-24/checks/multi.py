"""Finite checks for Sections 3 and 4. Run with Python 3.10+."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

if not __debug__:
    raise SystemExit("Enable assertions.")


def action(w):
    a, b = 0, 1
    for x in w:
        a, b = (1-a, 1-b) if x == "a" else (0, 0)
    return a, b


def words(n):
    return map("".join, product("ab", repeat=n))


@lru_cache(None)
def split(z, typ):
    for i, j in combinations(range(1, len(z)-1), 2):
        if (z[i] == z[j] and typ(z[:i]) == typ(z[:j])
                and typ(z[i+1:]) == typ(z[j+1:])):
            return z[:i], z[i:j], z[i], z[j+1:]
    raise AssertionError(z)


def gap(word, pair):
    left, right = pair
    assert word.startswith(left) and word.endswith(right)
    assert len(word) > len(left)+len(right)
    return word[len(left):-len(right)]


def collect(w, typ, c):
    """Check both directions by extracting the two gaps from actual strings."""
    entries, tail, moves = {}, w, 0
    steps = 0
    while len(tail) >= c:
        steps += 1
        z, rest = tail[:c], tail[c:]
        if z not in entries:
            entries[z], tail = z, rest
            continue
        p, u, a, q = split(z, typ)
        old = entries[z]
        i = (len(old)-len(p+a+q))//len(u)
        assert i >= 1 and old == p+u*i+a+q
        x = "".join(list(entries.values())[list(entries).index(z)+1:])
        new, short = p+u*(i+1)+a+q, p+a+q
        left, right = (p, z[len(p)+1:]), (p+u, q)
        assert [typ(b) for b in left] == [typ(b) for b in right]
        for witness in (old, new):
            assert gap(witness, left) == gap(witness, right)
        assert gap(old+x+z, left) == gap(new+x+short, right)
        entries[z], tail = new, short+rest
        moves += 1
    out = "".join(entries.values())+tail
    assert steps <= len(w) and len(entries) <= 2**c
    assert typ(w) == typ(out) and Counter(w) == Counter(out)
    return moves


def reduction():
    assert action("ab") != action("ba")
    rng, total, moves = Random(133), 0, 0
    for typ, size in ((lambda _: 0, 1), (lambda w: len(w) % 2, 2),
                      (frozenset, 3), (action, 4)):
        c = 3+2*size**2
        if size == 1:
            for n in range(14):
                for w in words(n):
                    moves += collect(w, typ, c)
                    total += 1
        for _ in range(140):
            z, y = ("".join(rng.choices("ab", k=c)) for _ in range(2))
            for w in (z+z, z+y+z, z*7+y+z, "a"*(5*c), ("ab"*c)*6):
                moves += collect(w, typ, c)
                total += 1
    print("Reduction inputs and bidirectional transfers", total, moves)


def budgets():
    """Small weighted trees. Each position is the path to its writing node."""
    rng = Random(143)
    trials = 0
    for _ in range(500):
        rank, height = rng.randint(1, 4), rng.randint(1, 6)
        nodes = {}

        def build(v):
            r = rng.randint(0, rank) if len(v)+1 < height else 0
            for j in range(r):
                build(v+(j,))
            t = rng.randint(int(r == 0), 6)
            cost = t+sum(nodes[v+(j,)][1] for j in range(r))
            m = rng.randint(1, cost)
            n = t+sum(nodes[v+(j,)][0] for j in range(r))
            nodes[v] = n, m, r, cost, t

        build(())
        T = max(node[3] for node in nodes.values())

        def saving(v):
            return nodes[v][0]-nodes[v][1]

        for k in range(nodes[()][0]):
            trials += 1
            v, rem, taken = (), k, []
            if saving(()) <= rem:
                taken.append(())
            else:
                while True:
                    for j in range(nodes[v][2]):
                        u = v+(j,)
                        if saving(u) > rem:
                            v = u
                            break
                        taken.append(u)
                        rem -= saving(u)
                    else:
                        break
            assert len(taken) <= 1+rank*height
            covered = set()
            for u in taken:
                sub = {p for p in nodes if p[:len(u)] == u}
                assert not sub & covered
                covered |= sub
            delta = sum(nodes[v][4] for v in covered)-sum(nodes[v][1] for v in taken)
            assert 0 <= k-delta < T
    print("Budgets on 500 weighted trees", trials)


def comparisons():
    """Test the rectangle implication as a string operation, without assuming
    a particular finite fixture is a shortest target satisfying the promise.
    Child j has components in several runs. Reversing a component order
    changes crossings. Short yields contain letters absent from the runs.
    """
    total = mixed = 0
    for group in [(0,), (0, 0), (0, 1), (0, 0, 1), (0, 1, 2)]:
        d, h = len(group), max(group)+1
        blocks = ("ab", "c", "def")[:h]
        counts = ((2, 7, 4, 5, 3), (6, 2, 3, 5, 7), (3, 4, 7, 2, 5))
        for rev in product((False, True), repeat=d):
            def components(selection):
                parts, res, moved = [], [], [0]*h
                for i, g in enumerate(group):
                    b = blocks[g]
                    order = range(4, -1, -1) if rev[i] else range(5)
                    chunks = [b]+[chr(120+i) if j in selection else
                                  b*counts[i][j] for j in order]+[b]
                    raw = "".join(chunks)
                    parts.append(raw)
                    # Maximal runs of unchanged full blocks between inserted letters.
                    marker = chr(120+i)
                    stretches = raw.split(marker)
                    res.append(marker.join(b if s else "" for s in stretches))
                    moved[g] += (len(raw)-len(res[-1]))//len(b)
                return parts, tuple(res), tuple(moved)

            def fill(heads, parts):
                pieces = []
                for g, b in enumerate(blocks):
                    middle = b.join(parts[i] for i in range(d) if group[i] == g)
                    pieces.append(b*heads[g]+b*3+middle+b)
                return "#".join(pieces)

            original, _, _ = components(())
            w = fill([1]*h, original)
            seen = {}
            for mask in product((False, True), repeat=5):
                raw, res, moved = components({j for j, bit in enumerate(mask) if bit})
                powers = tuple(1+m for m in moved)
                native = fill([1]*h, raw)
                gathered = fill(powers, res)
                assert Counter(native) == Counter(gathered)
                for prev, old in seen.setdefault(res, []):
                    if len(old) == len(gathered):
                        continue
                    u, v = (prev, powers) if len(old) > len(gathered) else (powers, prev)
                    assert len(fill(u, res)) > len(fill(v, res))
                    result = []
                    for run, b, i, j in zip(w.split("#"), blocks, u, v):
                        assert run.startswith(b*(i+4))
                        result.append(b*j+run[i*len(b):])
                    shorter = "#".join(result)
                    assert len(w)-len(shorter) == abs(len(old)-len(gathered))
                    assert list(map(set, result)) == list(map(set, w.split("#")))
                    total += 1
                    mixed += int(any(i < j for i, j in zip(u, v)))
                seen[res].append((powers, gathered))
    assert mixed > 0
    print("Transfers to original runs and those growing an individual power", total, mixed)


if __name__ == "__main__":
    reduction()
    budgets()
    comparisons()
