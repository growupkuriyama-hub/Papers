"""Finite diagnostic for Lemma 5.4 (returns in the minimal ideal), Paper 13.

Not a proof. For random transformation semigroups on up to four points,
take x in the minimal ideal, random w_l in S with identity, sigma_l = x w_l,
and check that among r = 2|S|+1 prefixes p_j some a<b<c give
sigma_a..sigma_{b-1} x = sigma_b..sigma_{c-1} x = x.
"""
import random

if not __debug__:
    raise SystemExit("Enable assertions.")


def mul(f, g):  # right action: first f, then g
    return tuple(g[i] for i in f)


def closure(gens):
    s, frontier = set(gens), list(gens)
    while frontier:
        f = frontier.pop()
        for g in gens:
            h = mul(f, g)
            if h not in s:
                s.add(h)
                frontier.append(h)
    return s


def minimal_ideal(s):
    rank = min(len(set(f)) for f in s)
    return [f for f in s if len(set(f)) == rank]


def check(seed):
    rng = random.Random(seed)
    n = rng.randint(2, 4)
    gens = [tuple(rng.randrange(n) for _ in range(n))
            for _ in range(rng.randint(1, 3))]
    s = sorted(closure(gens))
    ident = tuple(range(n))
    k = minimal_ideal(s)
    # the minimal ideal is an ideal: closed under multiplication by S
    assert all(mul(a, f) in k and mul(f, a) in k for a in s for f in k)
    r = 2*len(s)+1
    x = rng.choice(k)
    sig = [mul(x, rng.choice(s+[ident])) for _ in range(r-1)]

    def prod(a, b):  # sigma_a ... sigma_{b-1} x, 1-based
        v = ident
        for l in range(a, b):
            v = mul(v, sig[l-1])
        return mul(v, x)
    p = [prod(1, j) for j in range(1, r+1)]
    seen = {}
    for j, v in enumerate(p, 1):
        seen.setdefault(v, []).append(j)
    a, b, c = next(js[:3] for js in seen.values() if len(js) >= 3)
    assert prod(a, b) == x and prod(b, c) == x
    return len(s)


sizes = [check(seed) for seed in range(3000)]
print("cases", len(sizes), "largest semigroup", max(sizes))
