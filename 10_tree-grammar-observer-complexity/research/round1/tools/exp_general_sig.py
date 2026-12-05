"""Round 1e: data lower bound for every two-element observer with a non-affine
operation, over an ARBITRARY signature (general 'pool' construction of Theorem 5.14).
Tests: hand-picked signatures and random two-element algebras."""
import sys, os, json, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from treelib import *
from exp_dichotomy import role_conditions
random.seed(20261205)

def height(t): return 1 + max([height(c) for c in t[1:]], default=0)
def subs(t, acc):
    acc.add(t)
    for c in t[1:]: subs(c, acc)
    return acc

def construct(sig, alg, n):
    """sig: dict symbol->arity; alg: symbol->function on {0,1}. Returns grammar, start, rare value, info"""
    # 1. shortest ground terms of each value
    U = [(('V', alg[f](*ps)), f, [('V', p) for p in ps]) for f, k in sig.items() for ps in itertools.product((0, 1), repeat=k)]
    d, rep = typed_min_sizes(U, {s: (lambda *a: 0) for s in sig})
    dv, repv = typed_min_sizes([(x, f, ch) for x, f, ch in U], {f: alg[f] for f in sig})
    kappa = {}
    for (x, p), t in repv.items():
        v = x[1]
        if v not in kappa or size(t) < size(kappa[v]): kappa[v] = t
    if set(kappa) != {0, 1}: return None
    # 2. non-affine op, point, indices with nonzero second difference
    found = None
    for f, k in sig.items():
        if k < 2: continue
        for x in itertools.product((0, 1), repeat=k):
            for i, j in itertools.combinations(range(k), 2):
                def fx(yi, yj):
                    z = list(x); z[i] ^= yi; z[j] ^= yj; return alg[f](*z)
                if fx(0, 0) ^ fx(1, 0) ^ fx(0, 1) ^ fx(1, 1):
                    found = (f, k, x, i, j); break
            if found: break
        if found: break
    if not found: return None
    f, k, x, i, j = found
    Fb = lambda yi, yj: alg[f](*[yi if l == i else yj if l == j else x[l] for l in range(k)])
    for al, be, ga in itertools.product((0, 1), repeat=3):
        if all(Fb(p, q) == (((p ^ al) & (q ^ be)) ^ ga) for p in (0, 1) for q in (0, 1)): break
    # 3. reduce to base case by mirror (swap i,j) and complement (swap marker values)
    for comp, mir in itertools.product((0, 1), repeat=2):
        p = (al, be, ga)
        if mir: p = (p[1], p[0], p[2])
        if comp: p = (1 - p[0], 1 - p[1], 1 - p[2])
        if p in [(0, 0, 0), (0, 0, 1), (0, 1, 0)]: break
    kind = {(0, 0, 0): 'AND', (0, 0, 1): 'NAND', (0, 1, 0): 'ANDNOT'}[p]
    pi, pj = (j, i) if mir else (i, j)
    fixed = {l: kappa[x[l]] for l in range(k) if l not in (i, j)}
    def node(u, v):                      # binary restriction as a tree: u at pi, v at pj
        return (f,) + tuple(u if l == pi else v if l == pj else fixed[l] for l in range(k))
    M = lambda val: kappa[val ^ comp]     # marker of 'base value' val
    def Gamma(u, v):
        if kind in ('AND', 'NAND'): return node(node(u, v), M(1))
        return node(u, node(M(1), v))
    # 4. tall level-0 tree beta_J
    H = max(height(t) for t in list(kappa.values()) + list(fixed.values()))
    # also ground subterms of the gadget templates (here only markers and fixed args occur)
    for tm in (Gamma(('#',), ('#',)),):
        for t in subtrees(tm):
            if '#' not in str(t): H = max(H, height(t))
    beta = M(1)
    while height(beta) <= H: beta = Gamma(beta, beta)
    pool = set()
    for t in list(kappa.values()) + list(fixed.values()) + [beta]: subs(t, pool)
    K = {t: ('K', idx) for idx, t in enumerate(sorted(pool, key=lambda t: (size(t), str(t))))}
    R = [(K[t], t[0], [K[c] for c in t[1:]]) for t in pool]
    A = lambda m: K[beta] if m == 0 else ('A', m)
    fx_nt = {l: K[fixed[l]] for l in fixed}
    def rule(lhs, u, v):
        return (lhs, f, [u if l == pi else v if l == pj else fx_nt[l] for l in range(k)])
    m1, m0 = K[M(1)], K[M(0)]
    for m in range(1, n + 1):
        if kind == 'AND':
            R += [rule(('C', m), A(m-1), A(m-1)), rule(A(m), ('C', m), m1), rule(A(m), A(m-1), m0)]
        elif kind == 'NAND':
            R += [rule(('C', m), A(m-1), A(m-1)), rule(('E', m), A(m-1), m0), rule(A(m), ('C', m), m1), rule(A(m), m1, ('E', m))]
        else:
            R += [rule(('N', m), m1, A(m-1)), rule(A(m), A(m-1), ('N', m)), rule(A(m), m0, A(m-1))]
    rare = 1 ^ comp
    return R, A(n), rare, {'op': f, 'arity': k, 'params': (al, be, ga), 'base': kind, 'comp': comp, 'mirror': mir,
                           '|beta_J|': size(beta), '|pool|': len(pool)}

def check(sig, alg, name, nmax=2, nth=7):
    res = {'name': name}
    for n in range(1, nmax + 1):
        out = construct(sig, alg, n)
        if out is None: return None
        R, S, rare, info = out
        ok, msg = role_conditions(R)
        assert ok, (name, msg)
        res['info'] = info
        L = enumerate_lang(R, S, 10 ** 4) if False else None
        # enumerate exactly: language finite; bound by size of rare tree
        du, _ = untyped_min_sizes(R)
        bound = 0
        big = max_tree_size(R, S)
        L = enumerate_lang(R, S, big)
        assert is_finite_lang({S}, [(x, ff, tuple(c)) for x, ff, c in R])
        assert max(size(t) for t in L) <= big
        triv = {s: (lambda *a: 0) for s in sig}
        rareT = [t for t in L if ev(alg, t) == rare]
        assert len(rareT) == 1, (name, n, len(rareT))
        s1 = not check_typed_substitutable_finite(L, triv)[0]
        s2 = not check_typed_substitutable_finite({t for t in L if ev(alg, t) != rare}, alg)[0]
        assert s1 and s2, (name, n)
        res['n=%d' % n] = {'|L|': len(L), 'rare size': size(rareT[0])}
    ths = []
    for n in range(1, nth + 1):
        R, S, rare, info = construct(sig, alg, n)
        th, ta, _ = theta_tau(R, alg)
        ths.append((n, len(R), th, ta))
    res['theta/tau'] = ths
    # linear growth of theta and rules, doubling of tau
    assert all(ths[m + 1][2] - ths[m][2] == ths[1][2] - ths[0][2] for m in range(1, len(ths) - 1)), ths
    assert all(ths[m + 1][3] >= 2 * ths[m][3] for m in range(len(ths) - 1)), ths
    return res

OUT = []
# hand-picked signatures
cases = [
 ('c/0,g=NOT,f=MAJ3', {'c': 0, 'g': 1, 'f': 3}, {'c': lambda: 0, 'g': lambda p: 1 - p, 'f': lambda x, y, z: int(x + y + z >= 2)}),
 ('c/0 (value 1),g=const0,f=NAND', {'c': 0, 'g': 1, 'f': 2}, {'c': lambda: 1, 'g': lambda p: 0, 'f': lambda x, y: 1 - (x & y)}),
 ('c/0,d/0 both 0, f=OR+g=NOT', {'c': 0, 'd': 0, 'g': 1, 'f': 2}, {'c': lambda: 0, 'd': lambda: 0, 'g': lambda p: 1 - p, 'f': lambda x, y: x | y}),
 ('c/0, f ternary x&~y xor z', {'c': 0, 'e': 0, 'f': 3}, {'c': lambda: 0, 'e': lambda: 1, 'f': lambda x, y, z: (x & (1 - y)) ^ z}),
]
for name, sig, alg in cases:
    r = check(sig, alg, name)
    OUT.append(r); print(name, r['info'], r['n=1'], r['n=2'], 'theta/tau', r['theta/tau'][-1])
# random two-element algebras
tested = 0
for trial in range(400):
    sig = {'c%d' % i: 0 for i in range(random.randint(1, 2))}
    for s in range(random.randint(1, 3)):
        sig['g%d' % s] = random.choice([1, 2, 2, 3])
    alg = {}
    for s, kk in sig.items():
        tb = {ps: random.randint(0, 1) for ps in itertools.product((0, 1), repeat=kk)}
        alg[s] = (lambda tb: (lambda *a: tb[a]))(tb)
    try:
        r = check(sig, alg, 'random%d' % trial, nmax=2, nth=5)
    except AssertionError as e:
        print('FAIL', trial, sig, e); raise
    if r is None: continue
    tested += 1
    OUT.append(r)
print('random onto non-affine two-element algebras tested:', tested, '(all passed: role conditions, unique rare tree, substitutability n<=2, linear theta, doubling tau)')
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_general_sig.json'), 'w'), indent=1, default=str)
