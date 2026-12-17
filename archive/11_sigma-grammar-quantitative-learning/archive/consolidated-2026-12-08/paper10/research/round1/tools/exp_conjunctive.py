"""Round 1f: lower bound from a conjunctive context (Gamma, R) over ANY finite algebra.
Gamma: a tree with leaves ('x',), ('y',) each once (others ground); R: set of realized values with
Gamma(x,y) in R  <=>  x in R and y in R   (for all realized x, y).
Construction: root-split Gamma'' (u,v) = s-subtree[x:=c[u], y:=c[v]], R' = c^{-1}(R);
B(u,v)=Gamma''(u,v), Pi(u)=Gamma''(rho, Gamma''(u,kappa)); tall base beta_J; canonical pattern grammar."""
import sys, os, json, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from treelib import *
from exp_dichotomy import role_conditions
random.seed(20261205)
X, Y = ('x',), ('y',)

def height(t): return 1 + max([height(c) for c in t[1:]], default=0)
def subst(t, m):
    if t in m: return m[t]
    return t[:1] + tuple(subst(c, m) for c in t[1:])
def path(t, leaf, p=()):
    if t == leaf: return p
    for i, c in enumerate(t[1:]):
        r = path(c, leaf, p + (i,))
        if r is not None: return r
    return None
def at(t, p):
    for i in p: t = t[1 + i]
    return t
def replace_at(t, p, s):
    if not p: return s
    return t[:1 + p[0]] + (replace_at(t[1 + p[0]], p[1:], s),) + t[2 + p[0]:]

def realized(sig, alg):
    U = [(('V', alg[f](*ps)), f, [('V', p) for p in ps]) for f, k in sig.items() for ps in itertools.product(range(3), repeat=k)]
    # carrier assumed subset of range(4)
    return None

def ground_reps(sig, alg, carrier):
    U = [(('V', alg[f](*ps)), f, [('V', p) for p in ps]) for f, k in sig.items() for ps in itertools.product(carrier, repeat=k)]
    U = [r for r in U if r[0][1] in carrier]
    d, rep = typed_min_sizes(U, {f: alg[f] for f in sig})
    best = {}
    for (x, p), t in rep.items():
        if p not in best or size(t) < size(best[p]): best[p] = t
    return best          # value -> shortest ground term (realized values = keys)

def is_conjunctive(Gam, R, sig, alg, B):
    ev2 = lambda a, b: ev(alg, subst(Gam, {X: GT[a], Y: GT[b]}))
    return all((ev2(a, b) in R) == (a in R and b in R) for a in B for b in B)

def build(Gam, R, sig, alg, n):
    global GT
    GT = ground_reps(sig, alg, CAR)
    B = set(GT)
    px, py = path(Gam, X), path(Gam, Y)
    k = 0
    while k < min(len(px), len(py)) and px[k] == py[k]: k += 1
    sp = px[:k]
    s = at(Gam, sp)
    c = replace_at(Gam, sp, HOLE)
    cval = lambda p: ev(alg, plug(c, GT[p]))
    Rp = {p for p in B if cval(p) in R}
    assert Rp and Rp != B
    G2 = lambda u, v: subst(s, {X: plug(c, u), Y: plug(c, v)})
    rho = GT[min(Rp)]; kap = GT[min(B - Rp)]
    Pi = lambda u: G2(rho, G2(u, kap))
    grounds = [t for tm in (G2(('#',), ('#',)), Pi(('#',))) for t in subtrees(tm) if '#' not in str(t)] + [rho, kap]
    H = max(height(t) for t in grounds)
    beta = rho
    while height(beta) <= H: beta = G2(beta, beta)
    nt = {}
    def N(t):
        if t[0] == '#A': return ('A', t[1])
        if t not in nt: nt[t] = ('K', len(nt))
        return nt[t]
    rules = set()
    def add_sub(t):           # rules for all proper patterns below t (not variables)
        for ch in t[1:]:
            if ch[0] == '#A': continue
            add_sub(ch)
            rules.add((N(ch), ch[0], tuple(N(g) for g in ch[1:])))
    for m in range(1, n + 1):
        A = beta if m == 1 else ('#A', m - 1)
        for tmpl in (G2(A, A), Pi(A)):
            add_sub(tmpl)
            rules.add((('A', m), tmpl[0], tuple(N(g) for g in tmpl[1:])))
    # beta itself (A_0 = K_beta) rules
    add_sub(('dummy', beta)); 
    R_ = [(x, f, list(ch)) for x, f, ch in rules if f != 'dummy']
    return R_, ('A', n), Rp, {'split_depth': len(sp), '|beta_J|': size(beta)}

def check(name, sig, alg, Gam, R, nmax=2, nth=6):
    out = {'name': name}
    for n in range(1, nmax + 1):
        Rg, S, Rp, info = build(Gam, R, sig, alg, n)
        ok, msg = role_conditions(Rg); assert ok, (name, msg)
        big = max_tree_size(Rg, S)
        L = enumerate_lang(Rg, S, big)
        assert is_finite_lang({S}, [(x, f, tuple(c)) for x, f, c in Rg])
        triv = {f: (lambda *a: 0) for f in sig}
        rareT = [t for t in L if ev(alg, t) in Rp]
        assert len(rareT) == 1, (name, n, len(rareT))
        assert not check_typed_substitutable_finite(L, triv)[0], name
        assert not check_typed_substitutable_finite({t for t in L if ev(alg, t) not in Rp}, alg)[0], name
        out['n=%d' % n] = {'|L|': len(L), 'rare size': size(rareT[0]), **info}
    seq = []
    for n in range(1, nth + 1):
        Rg, S, Rp, info = build(Gam, R, sig, alg, n)
        th, ta, _ = theta_tau(Rg, alg)
        dt, _ = typed_min_sizes(Rg, alg)
        rare = min(sz for (Xn, p), sz in dt.items() if Xn == S and p in Rp)
        assert ta >= rare
        seq.append((n, len(Rg), th, ta, rare))
    assert all(seq[i + 1][2] - seq[i][2] == seq[2][2] - seq[1][2] for i in range(1, len(seq) - 1)), seq
    assert all(seq[i + 1][4] >= 2 * seq[i][4] for i in range(len(seq) - 1)), seq
    out['theta/tau'] = seq
    return out

OUT = []
CAR = (0, 1, 2)
S3 = {'a': 0, 'b': 0, 'c': 0, 'f': 2}
cases = [
 ('Z3 multiplication, R={1,2}', S3, {'a': lambda: 0, 'b': lambda: 1, 'c': lambda: 2, 'f': lambda x, y: (x * y) % 3}, ('f', X, Y), {1, 2}),
 ('chain min, R={2}', S3, {'a': lambda: 0, 'b': lambda: 1, 'c': lambda: 2, 'f': min}, ('f', X, Y), {2}),
 ('chain min, R={1,2}', S3, {'a': lambda: 0, 'b': lambda: 1, 'c': lambda: 2, 'f': min}, ('f', X, Y), {1, 2}),
 ('non-root-split g(f(x,y))', {'a': 0, 'b': 0, 'g': 1, 'f': 2},
   {'a': lambda: 0, 'b': lambda: 1, 'g': lambda p: {0: 2, 1: 1, 2: 0}[p], 'f': lambda x, y: 1 if x == y == 1 else 0}, ('g', ('f', X, Y)), {1}),
 ('ternary with constant arg', {'a': 0, 'b': 0, 'c': 0, 'k': 3},
   {'a': lambda: 0, 'b': lambda: 1, 'c': lambda: 2, 'k': lambda x, y, z: min(x, y) if z == 2 else 0}, ('k', X, Y, ('c',)), {2}),
]
for name, sig, alg, Gam, R in cases:
    GT = ground_reps(sig, alg, CAR)
    assert is_conjunctive(Gam, R, sig, alg, set(GT)), name
    r = check(name, sig, alg, Gam, R)
    OUT.append(r); print(r['name'], r['n=2'], 'theta/tau', r['theta/tau'][-1])
# random three-element algebras: search small conjunctive contexts
CANDS = [('f', X, Y), ('f', Y, X), ('g', ('f', X, Y)), ('f', ('g', X), Y), ('f', X, ('g', Y)), ('f', ('g', X), ('g', Y)),
         ('f', ('f', X, Y), ('c0',)), ('f', ('c0',), ('f', X, Y))]
found = tested = 0
for trial in range(600):
    sig = {'c0': 0, 'c1': 0, 'g': 1, 'f': 2}
    alg = {'c0': (lambda v: (lambda: v))(0), 'c1': (lambda v: (lambda: v))(random.choice([1, 2]))}
    tg = {p: random.randrange(3) for p in CAR}; tf = {(p, q): random.randrange(3) for p in CAR for q in CAR}
    alg['g'] = (lambda tb: (lambda p: tb[p]))(tg); alg['f'] = (lambda tb: (lambda p, q: tb[(p, q)]))(tf)
    GT = ground_reps(sig, alg, CAR); B = set(GT)
    if len(B) < 3: continue
    tested += 1
    for Gam in CANDS:
        hit = None
        for rs in range(1, len(B)):
            for R in itertools.combinations(sorted(B), rs):
                if is_conjunctive(Gam, set(R), sig, alg, B): hit = set(R); break
            if hit: break
        if hit:
            r = check('rand%d' % trial, sig, alg, Gam, hit, nmax=2, nth=5)
            found += 1; OUT.append(r); break
print('random 3-element algebras with full image:', tested, '; with a conjunctive context among candidates:', found, '; all passed the construction checks')
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_conjunctive.json'), 'w'), indent=1, default=str)
