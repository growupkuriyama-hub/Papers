"""Exact cancellation number kappa for a finite algebra with constants for every element and
one binary symbol f.  A configuration is a linear polynomial F (tree over f, constants, variables)
with base/alternative values (v_i, v'_i) for its variables; it is FULLY SENSITIVE if every nonempty
switch changes F.  Abstract state of a subtree with >=1 variable: (b, S) = (base value,
values reachable by nonempty switches); fully sensitive iff b not in S.  Composition is exact.
kappa - 1 = sup number of variables of a fully sensitive configuration (infinite if unbounded)."""
import itertools, json, os, sys
B = (0, 1, 2)
def deep_values(tab):
    # values of trees with >= 2 nodes (constants for all elements, one binary symbol)
    return {tab[(x, y)] for x in B for y in B}
def kappa(tab, cap=10 ** 6, base=None, alt=None):
    f = lambda x, y: tab[(x, y)]
    base = B if base is None else base
    alt = B if alt is None else alt
    # leaves: variable with base p (in `base`), alternative p' != p  -> (p, {p'}) with 1 variable
    best = {}                       # state -> max #variables among fully sensitive configurations
    for p in base:
        for q in alt:
            if p != q: best[(p, frozenset([q]))] = 1
    if not best:
        return 1, best              # no fully sensitive configuration at all
    changed = True; rounds = 0
    while changed:
        changed = False; rounds += 1
        items = list(best.items())
        new = {}
        def offer(st, n):
            b, S = st
            if b in S: return
            n = min(n, cap)
            if new.get(st, 0) < n: new[st] = n
        for (b1, S1), n1 in items:
            # one variable child, other child constant c (both orders)
            for c in B:
                offer((f(b1, c), frozenset(f(x, c) for x in S1)), n1)
                offer((f(c, b1), frozenset(f(c, x) for x in S1)), n1)
            for (b2, S2), n2 in items:
                S = frozenset([f(x, y) for x in S1 for y in S2 | {b2}] + [f(x, y) for x in S1 | {b1} for y in S2])
                offer((f(b1, b2), S), n1 + n2)
        for st, n in new.items():
            if best.get(st, 0) < n:
                best[st] = n; changed = True
        if rounds > 60 or max(best.values()) >= cap:
            return float('inf'), best
    return 1 + max(best.values()), best

data = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_three_element.json')))
reps = data['other_orbit_reps']
out = []
for vals in reps:
    tab = {(x, y): vals[3 * x + y] for x in B for y in B}
    k, _ = kappa(tab, cap=200)
    ks, _ = kappa(tab, cap=200, base=deep_values(tab))
    kss, _ = kappa(tab, cap=200, base=deep_values(tab), alt=deep_values(tab))
    out.append((vals, k, ks, kss))
fin = [o for o in out if o[2] != float('inf')]
inf = [o for o in out if o[2] == float('inf')]
print('102 "other" orbits: kappa (all bases) infinite:', sum(1 for o in out if o[1] == float('inf')),
      '; kappa* (bases in D) finite:', len(fin), ' max kappa* =', max(o[2] for o in fin) if fin else None, '; kappa* infinite:', len(inf))
fin2 = [o for o in out if o[3] != float('inf')]
print('kappa** (bases and alternatives in D) finite:', len(fin2), ' max =', max(o[3] for o in fin2), '; infinite:', len(out) - len(fin2))
for vals, k, ks, kss in [o for o in out if o[3] == float('inf')][:12]: print('   kappa** infinite:', [vals[0:3], vals[3:6], vals[6:9]])
for vals, k, ks, kss in []: print('   kappa* infinite:', [vals[0:3], vals[3:6], vals[6:9]], 'D =', sorted({vals[i] for i in range(9)}))
for name, tb in [('x+y mod 3', lambda x, y: (x + y) % 3), ('min (conj)', min), ('x*y mod 3 (conj)', lambda x, y: x * y % 3), ('proj x', lambda x, y: x)]:
    t = {(x, y): tb(x, y) for x in B for y in B}
    print('sanity', name, 'kappa* =', kappa(t, cap=200, base=deep_values(t))[0])
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_kappa.json'), 'w'), default=str)
