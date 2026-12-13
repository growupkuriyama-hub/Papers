"""Small exhaustive checks for the image argument and the radix construction."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Enable assertions.")


def returns():
    def mul(a, b):
        return tuple(b[i] for i in a)

    full = list(product(range(3), repeat=3))
    restored = failures = 0
    for x, u, w in product(full, repeat=3):
        p = mul(u, x)
        if mul(p, w) != p:
            continue
        if len(set(p)) == len(set(x)):
            assert mul(x, w) == x
            restored += 1
        elif mul(x, w) != x:
            failures += 1
    assert failures > 0
    print("Equal-image returns and failures without the size condition", restored, failures)


def radix(K, d):
    weights = tuple(K**i for i in range(d))
    total = K**d

    @lru_cache(None)
    def legal(offset):
        if offset == total:
            return {()}
        return {(i,)+w for i, value in enumerate(weights)
                if offset % value == 0 and offset+value <= total
                for w in legal(offset+value)}

    # Actual binary grammar. Count shortest full uses of every production.
    assert K > 1 and not K & (K-1)
    lang = {(0,)}
    shortest = {0: 1}
    rules = [(0, ())]
    for i in range(1, d+1):
        for _ in range(K.bit_length()-1):
            child = len(shortest)-1
            parent = child+1
            lang = {x+y for x in lang for y in lang}
            shortest[parent] = 2*shortest[child]
            rules.append((parent, (child, child)))
        if i < d:
            shortest[parent] = 1
            lang.add((i,))
            rules.append((parent, ()))
    assert lang == legal(0)
    assert {w for w in lang if max(w) == 0} == {(0,)*total}
    outside = {parent: 0}
    uses = []
    for v, children in reversed(rules):
        cost = outside[v]+(sum(shortest[u] for u in children) if children else 1)
        uses.append(cost)
        for u in children:
            outside[u] = min(outside.get(u, total), cost-shortest[u])
    assert max(uses) <= d*K

    # A common context of two factors of the same type must force
    # equality of the entire sets of contexts, including empty flanks.
    dist = defaultdict(set)
    for w in lang:
        for i in range(len(w)):
            for j in range(i+1, len(w)+1):
                dist[w[i:j]].add((w[:i], w[j:]))
    seen = {}
    for x, contexts in dist.items():
        for ctx in contexts:
            assert seen.setdefault((max(x), ctx), contexts) == contexts
    print("K, d, words, factors, rule thickness", K, d, len(lang), len(dist), max(uses))


def batches():
    # Finite derivation of the collection identity using exactly the
    # available commutations, with no cancellation of context letters.
    groups = boundaries = 0
    for m in (2, 3, 4):
        for pos in combinations(range(13), m+2):
            dist = {j-i for i, j in combinations(pos, 2)}
            p = min(dist)
            a, end = pos[1]-p, pos[-2]+p
            assert pos[0] <= a and end <= pos[-1]
            for length in range(1, p+1):
                w = 'z'+'a'*(p-length)
                raw = 'a'*p + ''.join('z'+'a'*(j-i-length)
                                      for i, j in zip(pos[1:-1], pos[2:-1]+(end,)))
                v, power, prefix = raw, 1, 0
                for i, j in zip(pos[1:-2], pos[2:-1]):
                    d = j-i
                    assert {p, d} <= dist
                    rest = v[prefix+d+power*len(w):]
                    # Move a^p right through w^power, then a^d left.
                    start = 'a'*prefix
                    assert v == start+'a'*p+w*power+'a'*(d-p)+rest
                    v = start+w*power+'a'*d+rest
                    v = start+'a'*d+w*power+rest
                    prefix += d-p
                    power += 1
                u = end-a-m*p
                assert u == p+prefix and v == 'a'*u+w*m
                assert len(v) == end-a-m*(length-1)
                groups += 1

    # Three unequal protected prefixes, including adjacent full intervals.
    for u, widths, gaps in product(product(range(1, 5), repeat=3),
                                   range(1, 6), product(range(4), repeat=2)):
        span = sum(u)+3*widths+sum(gaps)
        starts = [2*span+u[0]]
        for gap, pref in zip(gaps, u[1:]):
            starts.append(starts[-1]+widths+gap+pref)
        D = starts[-1]-starts[0]
        assert starts[-1]+widths == 3*span
        assert 0 <= starts[-1]-2*D <= starts[-1]-u[-1]
        for i, j in combinations(range(3), 2):
            segment = sum(u[i:j+1])+(j-i+1)*widths+sum(gaps[i:j])
            assert segment-u[i]-widths == starts[j]-starts[i]
            boundaries += 1
    print("Collected batches and protected boundaries", groups, boundaries)


if __name__ == "__main__":
    batches()
    returns()
    for K, d in [(2, 2), (2, 3), (2, 4), (4, 2)]:
        radix(K, d)
