"""Run the relative-conjunctive construction (Thm 5.20) on every table that has a relative but no
absolute conjunctive context: explicit translation contexts, grammar, (D),(R), substitutability,
unique R-valued tree, doubling of the least R-valued tree, linear theta."""
import itertools, json, os, sys, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    from treelib import *
    from exp_three_element import conj_context
    from exp_three_element_rel import rel_conj
    from exp_dichotomy import role_conditions
B = (0, 1, 2); X, Y = ('x',), ('y',)
def tmonoid_terms(tab):
    gens = [(('f', ('c%d' % c,), HOLE), tuple(tab[(c, p)] for p in B)) for c in B] + \
           [(('f', HOLE, ('c%d' % c,)), tuple(tab[(p, c)] for p in B)) for c in B]
    P = {B: HOLE}; frontier = [B]
    while frontier:
        u = frontier.pop()
        for ctx, g in gens:
            w = tuple(g[u[p]] for p in B)
            if w not in P: P[w] = plug(ctx, P[u]); frontier.append(w)
    return P
def subst(t, m):
    if t in m: return m[t]
    return t[:1] + tuple(subst(c, m) for c in t[1:])
def height(t): return 1 + max([height(c) for c in t[1:]], default=0)
def build(tab, n):
    v1, v2, order, S, R = rel_conj(tab)
    P = tmonoid_terms(tab)
    cx, cy = plug(P[v1], X), plug(P[v2], Y)
    Gam = ('f', cx, cy) if order == 0 else ('f', cy, cx)
    G = lambda u, v: subst(Gam, {X: u, Y: v})
    rho = ('c%d' % min(R),); kap = ('c%d' % min(set(S) - set(R)),)
    Pi = lambda u: G(rho, G(u, kap))
    grounds = [t for tm in (G(('#',), ('#',)), Pi(('#',))) for t in subtrees(tm) if '#' not in str(t)]
    H = max(height(t) for t in grounds)
    beta = rho
    while height(beta) <= H: beta = G(beta, beta)
    nt = {}
    def N(t):
        if t[0] == '#A': return ('A', t[1])
        if t not in nt: nt[t] = ('K', len(nt))
        return nt[t]
    rules = set()
    def add_sub(t):
        for ch in t[1:]:
            if ch[0] == '#A': continue
            add_sub(ch); rules.add((N(ch), ch[0], tuple(N(g) for g in ch[1:])))
    for m in range(1, n + 1):
        A = beta if m == 1 else ('#A', m - 1)
        for tm in (G(A, A), Pi(A)):
            add_sub(tm); rules.add((('A', m), tm[0], tuple(N(g) for g in tm[1:])))
    add_sub(('dummy', beta))
    return [(x, f, list(c)) for x, f, c in rules], ('A', n), set(R), set(S)
alg_of = lambda vals: {'c0': lambda: 0, 'c1': lambda: 1, 'c2': lambda: 2, 'f': lambda x, y: vals[3 * x + y]}
checked = 0
for vals in itertools.product(B, repeat=9):
    tab = {(x, y): vals[3 * x + y] for x in B for y in B}
    if conj_context(tab) is not None or rel_conj(tab) is None: continue
    alg = alg_of(vals)
    for n in (1, 2):
        Rg, S0, R, S = build(tab, n)
        assert role_conditions(Rg)[0], vals
        L = enumerate_lang(Rg, S0, max_tree_size(Rg, S0))
        rare = [t for t in L if ev(alg, t) in R]
        assert len(rare) == 1, (vals, n)
        assert not check_typed_substitutable_finite(L, {s: (lambda *a: 0) for s in alg})[0], vals
        assert not check_typed_substitutable_finite({t for t in L if ev(alg, t) not in R}, alg)[0], vals
    prev = None; ths = []
    for n in range(1, 7):
        Rg, S0, R, S = build(tab, n)
        dt, _ = typed_min_sizes(Rg, alg); du, _ = untyped_min_sizes(Rg)
        rmin = min(sz for (A, p), sz in dt.items() if A == S0 and p in R)
        if prev: assert rmin >= 2 * prev, (vals, n)
        prev = rmin; ths.append(max(du.values()))
    assert all(ths[i + 1] - ths[i] == ths[2] - ths[1] for i in range(1, 5)), ths
    checked += 1
print('relative-only tables checked with the full construction:', checked, '(all passed)')
