"""Search for conjunctive contexts on a two-element set S = {p,q} (a two-element semilattice
section) of the form u(g(v1 x, v2 y)) with u, v1, v2 in the translation monoid, without listing
the monoid: restrictions of the monoid to tuples are explored by BFS over the basic translations.
Returns (p, q) with Gamma(p,p) = p and Gamma(p,q) = Gamma(q,p) = Gamma(q,q) = q, or None."""
import itertools
from collections import deque
def gens(tab, n):
    return [tuple(tab[c][x] for x in range(n)) for c in range(n)] + [tuple(tab[x][c] for x in range(n)) for c in range(n)]
def reach(start, G):
    seen = {start}; dq = deque([start])
    while dq:
        s = dq.popleft()
        for g in G:
            t = tuple(g[x] for x in s)
            if t not in seen: seen.add(t); dq.append(t)
    return seen
def two_section(tab, n):
    G = gens(tab, n)
    # reverse reachability to targets (p,q,q,q): the set of 4-tuples that some u maps to the target
    pre = {}
    for s in itertools.product(range(n), repeat=4):
        pass
    # forward: for every 4-tuple compute reachable set lazily with memo of targets of interest
    memo = {}
    def can(tup, target):
        if tup not in memo: memo[tup] = reach(tup, G)
        return target in memo[tup]
    for p, q in itertools.permutations(range(n), 2):
        V = reach((p, q), G)                  # restrictions (v(p), v(q)) of monoid elements
        for (a1, b1) in V:
            for (a2, b2) in V:
                A = tab[a1][a2]; B1 = tab[a1][b2]; B2 = tab[b1][a2]; B3 = tab[b1][b2]
                if A in (B1, B2, B3): continue
                if can((A, B1, B2, B3), (p, q, q, q)): return (p, q, (a1, b1), (a2, b2))
    return None
