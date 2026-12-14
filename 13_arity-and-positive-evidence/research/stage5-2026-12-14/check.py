"""Regression checks, not substitutes for the proofs. Run with python3 -I."""
from pathlib import Path
from itertools import permutations, product
from functools import reduce
from random import Random
import re

root = Path(__file__).resolve().parents[2]
old = root / "research/archive/stage5-be3b258"


def claims(folder):
    pat = r'\\begin\{(theorem|lemma|corollary|proposition)\}(.*?)\\end\{\1\}'
    out = {}
    for path in sorted(folder.glob("*.tex")):
        for kind, body in re.findall(pat, path.read_text(), re.S):
            label = re.search(r'\\label\{([^}]+)\}', body)[1]
            assert label not in out
            out[label] = kind, " ".join(body.split())
    return out


langs = []
for sub in (".", "japanese"):
    a, b = claims(old / sub), claims(root / sub)
    assert a.keys() == b.keys() and len(a) == 52
    assert all(a[i][0] == b[i][0] for i in a)
    changes = sorted(i for i in a if a[i] != b[i])
    print(sub, len(a), "claims, changed wording:", changes)
    langs.append(({i: b[i][0] for i in b}, changes))
assert langs[0] == langs[1]
assert langs[0][1] == ["prop:ordinary", "prop:sharper"]

G = list(permutations(range(3)))
K = list(product(range(2), G, range(2)))
P = ((G[0], G[1]), (G[2], G[4]))
E = (0, G[0], 0)


def compose(g, h):
    return tuple(g[i] for i in h)


def mul(a, b):
    if a is None or b is None:
        return a or b
    i, g, j = a
    h, t, l = b
    return i, compose(compose(g, P[j][h]), t), l


def ratio(x, y):
    return compose(tuple(x[1].index(i) for i in range(3)), y[1])


S = K + [None]  # fresh identity
for v, x, y in product(S, K, S):
    assert ratio(mul(v, x), mul(v, mul(x, y))) == ratio(x, mul(x, y))
print("B.2 prefix ratios:", len(K)*len(S)**2)

rng = Random(1305)
c = len(G)
for _ in range(1000):
    gaps = rng.choices(K, k=c+1)
    orig, new = rng.choices(K, k=c), rng.choices(S, k=c)
    a = [(i, g, 0) for i, g, j in gaps]
    b = [(0, G[0], j) for i, g, j in gaps]
    assert all(reduce(mul, t) == u for t, u in zip(zip(a, [E]*(c+1), b), gaps))

    def evaluate(words):
        return reduce(mul, (z for pair in zip(gaps, words+[None]) for z in pair))

    seen = {}
    for j in range(c+1):
        words = new[:j]+orig[j:]
        value = reduce(mul, (reduce(mul, (E, b[k], w, a[k+1], E))
                             for k, w in enumerate(words)))
        assert reduce(mul, (a[0], value, b[-1])) == evaluate(words)
        if value in seen:
            i = seen[value]
            assert evaluate(orig[:i]+new[i:j]+orig[j:]) == evaluate(orig)
            break
        seen[value] = j
    else:
        raise AssertionError("no group collision")
print("A.3 noncommutative gap trials with optional empty replacements: 1000")

for N, h, tau, B in product(range(1, 9), range(12), range(1, 9), range(2, 45)):
    budget = (2*h+1+N)*tau
    m = 8*N*N*budget**2
    assert 4*(m*B-4) >= (m+4*(2*h+1))*(B+2)
print("5.6 site lower bound at C=8:", 8*12*8*43)

# The letters of a rule contribute their count. Test length recurrences
# independently of the particular linear, nondeleting templates.
from math import inf


def marked(n, rules, marked_id):
    # Exact tracking of the presence/absence of one marked rule.
    cost = [[inf, inf] for _ in range(n)]
    for _ in range(2*n):
        new = [[inf, inf] for _ in range(n)]
        for i, (a, t, children) in enumerate(rules):
            for bits in product(range(2), repeat=len(children)):
                flag = int(i == marked_id or any(bits))
                value = t + sum(cost[b][k] for b, k in zip(children, bits))
                new[a][flag] = min(new[a][flag], value)
        if cost == new:
            break
        cost = new
    return cost[0][1]


def via_excess(n, rules):
    mu = [inf]*n
    for _ in range(n):
        mu = [min(t+sum(mu[b] for b in ch) for a, t, ch in rules if a == u)
              for u in range(n)]
    delta = [t+sum(mu[b] for b in ch)-mu[a] for a, t, ch in rules]
    assert min(delta) >= 0
    dist = [0]+[inf]*(n-1)
    for _ in range(n-1):
        for (a, t, ch), weight in zip(rules, delta):
            for b in ch:
                dist[b] = min(dist[b], dist[a]+weight)
    return [mu[0]+dist[a]+d for (a, _, _), d in zip(rules, delta)]


examples = total = 0
for n, nullable in product(range(1, 7), (False, True)):
    for trial in range(30):
        rules = [(i, rng.randrange(int(not nullable), 6), ()) for i in range(n)]
        rules += [(i, 0, ((i+1) % n,)) for i in range(n)]
        rules += [(n-1, 0, (0, 0))]
        rules += [(rng.randrange(n), rng.randrange(5),
                   tuple(rng.randrange(n) for _ in range(rng.randrange(1, 4))))
                  for _ in range(n)]
        rules = list(dict.fromkeys(rules))
        assert via_excess(n, rules) == [marked(n, rules, i) for i in range(len(rules))]
        examples += 1
        total += len(rules)
print("2.4/8.1 marked vs. excess, grammars and individual minima:", examples, total)
