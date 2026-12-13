"""Small exhaustive checks for the image argument and the radix construction."""
from collections import defaultdict
from functools import lru_cache
from itertools import product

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


if __name__ == "__main__":
    returns()
    for K, d in [(2, 2), (2, 3), (2, 4), (4, 2)]:
        radix(K, d)
