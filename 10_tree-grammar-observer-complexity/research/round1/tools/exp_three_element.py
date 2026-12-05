"""Round 1g: exact decision of conjunctive contexts via translation monoids, and an exhaustive
survey of three-element algebras  Sigma = {c0,c1,c2 (constants 0,1,2), f binary}  (3^9 tables).
Every 2-context factors at the LCA of its holes:  c[ f(c1[x], c2[y]) ]  or  c[ f(c2[y], c1[x]) ],
so its map is u(f(v1 x, v2 y)) or u(f(v2 y, v1 x)) with u,v1,v2 in the translation monoid P1."""
import itertools, json, os, sys
B = (0, 1, 2)
def tmonoid(tab):
    """P1: maps B->B (as tuples) generated from identity by p -> f(c,p), p -> f(p,c)."""
    gens = [tuple(tab[(c, p)] for p in B) for c in B] + [tuple(tab[(p, c)] for p in B) for c in B]
    P = {B}; frontier = [B]
    while frontier:
        u = frontier.pop()
        for g in gens:
            w = tuple(g[u[p]] for p in B)      # g o u
            if w not in P: P.add(w); frontier.append(w)
    return P
SUBSETS = [frozenset(s) for k in (1, 2) for s in itertools.combinations(B, k)]
def conj_context(tab):
    P = tmonoid(tab)
    pre = {}                                  # sets S = u^{-1}(R)
    for R in SUBSETS:
        Ss = {frozenset(p for p in B if u[p] in R) for u in P}
        pre[R] = Ss
    for v1 in P:
        for v2 in P:
            for order in (0, 1):
                m = {(x, y): (tab[(v1[x], v2[y])] if order == 0 else tab[(v2[y], v1[x])]) for x in B for y in B}
                for R in SUBSETS:
                    want = {(x, y): (x in R and y in R) for x in B for y in B}
                    for S in pre[R]:
                        if all((m[xy] in S) == want[xy] for xy in m):
                            return (v1, v2, order, tuple(sorted(R)), tuple(sorted(S)))
    return None
def affine_Z3(tab):
    return any(all(tab[(x, y)] == (a * x + b * y + c) % 3 for x in B for y in B) for a in B for b in B for c in B)
def ess_unary(tab):
    dep_x = any(tab[(x, y)] != tab[(x2, y)] for x in B for x2 in B for y in B)
    dep_y = any(tab[(x, y)] != tab[(x, y2)] for x in B for y in B for y2 in B)
    return not (dep_x and dep_y)
def canon(tab):
    best = None
    for perm in itertools.permutations(B):
        inv = {perm[i]: i for i in B}
        for sw in (0, 1):
            t = tuple(perm[tab[(inv[x], inv[y]) if not sw else (inv[y], inv[x])]] for x in B for y in B)
            if best is None or t < best: best = t
    return best
counts = {'conj': 0, 'affine': 0, 'ess_unary': 0, 'other': 0}
others = {}
orbits = set()
for vals in itertools.product(B, repeat=9):
    tab = {(x, y): vals[3 * x + y] for x in B for y in B}
    cc = conj_context(tab)
    if cc: counts['conj'] += 1; continue
    if affine_Z3(tab): counts['affine'] += 1; continue
    if ess_unary(tab): counts['ess_unary'] += 1; continue
    counts['other'] += 1
    others.setdefault(canon(tab), vals)
print('19683 tables:', counts)
print('orbits (relabel + argument swap) among "other":', len(others))
for k, v in list(others.items())[:40]:
    print('  ', [v[0:3], v[3:6], v[6:9]])
json.dump({'counts': counts, 'other_orbit_reps': [list(v) for v in others.values()]},
          open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_three_element.json'), 'w'), indent=1)
