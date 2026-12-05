"""Relative conjunctive contexts with arbitrary outer translation u (non-rooted), on the 24 residual
classes of Sigma_3.  Gamma = u o f(v1 x, v2 y) (or swapped), S closed under Gamma, R proper nonempty
subset of S, Gamma(p,p') in R <=> p,p' in R on S."""
import itertools, json, os, sys, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
B = (0, 1, 2)
def tmonoid(tab):
    gens = [tuple(tab[(c, p)] for p in B) for c in B] + [tuple(tab[(p, c)] for p in B) for c in B]
    P = {B}; fr = [B]
    while fr:
        u = fr.pop()
        for g in gens:
            w = tuple(g[u[p]] for p in B)
            if w not in P: P.add(w); fr.append(w)
    return P
SUBS = [frozenset(s) for k in (2, 3) for s in itertools.combinations(B, k)]
def rel_conj_general(tab):
    P = tmonoid(tab)
    for u in P:
        for v1 in P:
            for v2 in P:
                for order in (0, 1):
                    m = {(x, y): u[tab[(v1[x], v2[y])] if order == 0 else tab[(v2[y], v1[x])]] for x in B for y in B}
                    for S in SUBS:
                        if any(m[(x, y)] not in S for x in S for y in S): continue
                        for k in range(1, len(S)):
                            for R in itertools.combinations(sorted(S), k):
                                R = set(R)
                                if all((m[(x, y)] in R) == (x in R and y in R) for x in S for y in S):
                                    return (u, v1, v2, order, sorted(S), sorted(R))
    return None
res = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_three_element_rel.json')))
hits = []
for v in res['residual_orbits']:
    tab = {(x, y): v[3 * x + y] for x in B for y in B}
    r = rel_conj_general(tab)
    if r: hits.append((v, r)); print('relative (non-rooted) conjunctive context:', [v[0:3], v[3:6], v[6:9]], r)
print('residual classes with a general relative conjunctive context:', len(hits), 'of', len(res['residual_orbits']))
