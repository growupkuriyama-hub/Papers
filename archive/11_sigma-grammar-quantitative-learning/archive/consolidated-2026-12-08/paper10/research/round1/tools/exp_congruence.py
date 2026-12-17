"""Congruence criterion: theta a congruence of (B, f) (constants irrelevant), the quotient observer
h/theta has property P (two-element quotient: affine; one-element: trivial), and the class-preserving
cancellation number kappa_theta (bases in D, alternatives theta-equivalent and different) is finite."""
import itertools, json, os, sys
B = (0, 1, 2)
def partitions():
    return [[{0, 1, 2}], [{0}, {1, 2}], [{1}, {0, 2}], [{2}, {0, 1}]]
def is_congruence(tab, P):
    cls = {x: i for i, b in enumerate(P) for x in b}
    return all(cls[tab[(x, y)]] == cls[tab[(x2, y2)]] for x in B for x2 in B for y in B for y2 in B
               if cls[x] == cls[x2] and cls[y] == cls[y2])
def quotient_P(tab, P):
    if len(P) == 1: return True
    cls = {x: i for i, b in enumerate(P) for x in b}
    q = {(cls[x], cls[y]): cls[tab[(x, y)]] for x in B for y in B}
    # two-element quotient algebra with constants of both values: P iff affine over Z2
    return (q[(0, 0)] ^ q[(0, 1)] ^ q[(1, 0)] ^ q[(1, 1)]) == 0
def kappa_theta(tab, P, cap=100):
    cls = {x: i for i, b in enumerate(P) for x in b}
    f = lambda x, y: tab[(x, y)]
    D = {tab[q] for q in itertools.product(B, repeat=2)}
    best = {}
    for p in D:
        for q in B:
            if q != p and cls[q] == cls[p]: best[(p, frozenset([q]))] = 1
    if not best: return 1
    for _ in range(80):
        items = list(best.items()); new = {}
        def offer(st, n):
            b, S = st
            if b in S: return
            if new.get(st, 0) < n: new[st] = min(n, cap)
        for (b1, S1), n1 in items:
            for c in B:
                offer((f(b1, c), frozenset(f(x, c) for x in S1)), n1)
                offer((f(c, b1), frozenset(f(c, x) for x in S1)), n1)
            for (b2, S2), n2 in items:
                S = frozenset([f(x, y) for x in S1 for y in S2 | {b2}] + [f(x, y) for x in S1 | {b1} for y in S2])
                offer((f(b1, b2), S), n1 + n2)
        ch = False
        for st, n in new.items():
            if best.get(st, 0) < n: best[st] = n; ch = True
        if max(best.values()) >= cap: return float('inf')
        if not ch: return 1 + max(best.values())
    return float('inf')
def congruence_certificate(tab):
    for P in partitions():
        if len(P) == 3: continue
        if not is_congruence(tab, P) or not quotient_P(tab, P): continue
        k = kappa_theta(tab, P)
        if k != float('inf'): return [sorted(b) for b in P], k
    return None
if __name__ == '__main__':
    res = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_hier.json')))
    resid = [v for v, c in res if c is None]
    out = []
    for v in resid:
        tab = {(x, y): v[3 * x + y] for x in B for y in B}
        c = congruence_certificate(tab); out.append((v, c))
        print([v[0:3], v[3:6], v[6:9]], '->', c)
    print('certified P by the congruence criterion:', sum(1 for _, c in out if c), 'of', len(out))
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_congruence.json'), 'w'), default=str)
