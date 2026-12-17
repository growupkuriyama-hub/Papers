"""E3/E4: typed substitutability of the lower-bound families (exhaustive for
small n), the reconstruction operator B_h, characteristic samples built from
G x h (Part B), exact language comparison.  Run from tools/: python3 -I exp_learning.py"""
import sys, os, json, random, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from treelib import *

random.seed(20261205)
OUT = {}
SIG = [('a', 0), ('b', 0), ('g', 1), ('f', 2)]

H_AND = {'a': lambda: 0, 'b': lambda: 1, 'g': lambda p: 0, 'f': lambda p, q: p & q}
H_XOR = {'a': lambda: 0, 'b': lambda: 1, 'g': lambda p: 0, 'f': lambda p, q: p ^ q}
H_3 = {'a': lambda: 0, 'b': lambda: 1, 'g': lambda p: 0,
       'f': lambda p, q: 1 if (p == 1 and q == 1) else 2}

def T(n):  # trees all of whose leaves are at depth n (2-element family)
    L = {('a',), ('b',)}
    for i in range(n):
        L = {('g', u) for u in L} | {('f', u, v) for u in L for v in L}
    return L

def T3(n):  # request family C1: T_i = {g^i(a)} u {f(u,v)}
    L = {('a',), ('b',)}
    chain = ('a',)
    for i in range(n):
        chain = ('g', chain)
        L = {chain} | {('f', u, v) for u in L for v in L}
    return L

def bfull(n):
    t = ('b',)
    for _ in range(n):
        t = ('f', t, t)
    return t

def G_L(n):   # Theorem C grammar for L_n
    R = [(('A', 0), 'a', []), (('A', 0), 'b', [])]
    for i in range(1, n + 1):
        R += [(('A', i), 'g', [('A', i - 1)]), (('A', i), 'f', [('A', i - 1), ('A', i - 1)])]
    return R, ('A', n)

def G_Lminus(n):
    R, _ = G_L(n)
    R = R + [(('B', 0), 'a', [])]
    for i in range(1, n + 1):
        R += [(('B', i), 'g', [('A', i - 1)]), (('B', i), 'f', [('B', i - 1), ('A', i - 1)]),
              (('B', i), 'f', [('A', i - 1), ('B', i - 1)])]
    return R, ('B', n)

def G_andxor(n):
    R = [(0, 'a', []), (0, 'b', [])]
    for i in range(1, n + 1):
        R += [(i, 'a', []), (i, 'f', [i - 1, i - 1])]
    return R, n

# ------------------------------------------------ E3: substitutability, exhaustive
e3 = []
for n in range(0, 4):
    Ln = T(n)
    R, S = G_L(n); Rm, Sm = G_Lminus(n)
    maxs = max(size(t) for t in Ln)
    assert enumerate_lang(R, S, maxs) == Ln
    Lm = Ln - {bfull(n)}
    assert enumerate_lang(Rm, Sm, maxs) == Lm
    assert [t for t in Ln if ev(H_AND, t) == 1] == [bfull(n)]
    triv = {'a': lambda: 0, 'b': lambda: 0, 'g': lambda p: 0, 'f': lambda p, q: 0}
    row = {'n': n, '|L_n|': len(Ln),
           'L_n untyped-substitutable': not check_typed_substitutable_finite(Ln, triv)[0],
           'L_n h_and-subst': not check_typed_substitutable_finite(Ln, H_AND)[0],
           'L_n^- h_and-subst': not check_typed_substitutable_finite(Lm, H_AND)[0],
           'L_n^- h_xor-subst': not check_typed_substitutable_finite(Lm, H_XOR)[0],
           'theta(G_L)': theta_tau(R, H_AND)[0], 'tau(G_L,h_and)': theta_tau(R, H_AND)[1],
           'theta(G_L^-)': theta_tau(Rm, H_AND)[0],
           'rules(G_L),rules(G_L^-)': (len(R), len(Rm))}
    e3.append(row)
    print('E3 2-element family', row)
for n in range(0, 4):
    L3 = T3(n)
    Lm3 = L3 - {bfull(n)}
    row = {'n': n, '|T_n| (3-element family)': len(L3),
           'T_n h3-subst': not check_typed_substitutable_finite(L3, H_3)[0],
           'T_n^- h3-subst': not check_typed_substitutable_finite(Lm3, H_3)[0],
           'T_n untyped-subst': not check_typed_substitutable_finite(L3, {'a': lambda: 0, 'b': lambda: 0, 'g': lambda p: 0, 'f': lambda p, q: 0})[0]}
    e3.append(row)
    print('E3 3-element family', row)
# original AND/XOR family languages
for n in range(1, 4):
    R, S = G_andxor(n)
    L = enumerate_lang(R, S, 2 ** (n + 1) - 1)
    alg_and = {'a': lambda: 0, 'b': lambda: 1, 'f': lambda p, q: p & q}
    alg_xor = {'a': lambda: 0, 'b': lambda: 1, 'f': lambda p, q: p ^ q}
    bad_and = check_typed_substitutable_finite(L, alg_and)[0]
    bad_xor = check_typed_substitutable_finite(L, alg_xor)[0]
    row = {'n': n, 'AND/XOR family |L|': len(L), 'and-subst': not bad_and, 'xor-subst': not bad_xor,
           'and-witness': str(bad_and[0]) if bad_and else None}
    e3.append(row)
    print('E3 AND/XOR family', row)
OUT['E3'] = e3

# ------------------------------------------------ E4: learner on finite targets
def run_finite(R, S, alg, carrier, name):
    L = enumerate_lang(R, S, 10 ** 6 if False else max(size(t) for t in enumerate_lang(R, S, 64)))
    t0 = time.perf_counter()
    K, N, P = char_sample(R, S, alg, carrier)
    starts, hr = learner(K, alg)
    dt = time.perf_counter() - t0
    assert K <= L
    fin = is_finite_lang(starts, hr)
    hyp = multi_start_lang(starts, hr, max(size(t) for t in L)) if fin else None
    th, ta, mu = theta_tau(R, alg)
    r = max(len(c) for _, _, c in R)
    bound = (N + P) * N * (1 + r * ta)
    rec = {'target': name, 'theta': th, 'tau': ta, 'refined_states N': N, 'refined_rules P': P,
           '#K': len(K), '||K||': sum(size(t) for t in K), 'bound (N+P)N(1+r tau)': bound,
           'hyp finite': fin, 'L(B(K))==L': hyp == L, 'hyp classes': len({x for x, _, _ in hr}),
           'time_s': round(dt, 4)}
    # random supersets K <= S' <= L
    ok = True
    Ll = list(L)
    for _ in range(5):
        extra = set(random.sample(Ll, min(len(Ll), random.randint(0, 20))))
        st2, hr2 = learner(K | extra, alg)
        if not is_finite_lang(st2, hr2) or multi_start_lang(st2, hr2, max(size(t) for t in L)) != L:
            ok = False
    rec['5 random supersets ok'] = ok
    return rec, K

e4 = []
for n in range(0, 4):
    R, S = G_L(n)
    rec, K = run_finite(R, S, H_AND, (0, 1), 'L_%d (h_and)' % n)
    rec['b_n in K'] = bfull(n) in K
    e4.append(rec); print('E4', rec)
    Rm, Sm = G_Lminus(n)
    rec, Km = run_finite(Rm, Sm, H_AND, (0, 1), 'L_%d^- (h_and)' % n)
    e4.append(rec); print('E4', rec)
    # illustration of the lower bound: K u Km without b_n
    st, hr = learner((K - {bfull(n)}) | Km, H_AND)
    hyp = multi_start_lang(st, hr, 2 ** (n + 2))
    print('   B((K\\{b_n}) u K^-) == L_n^- :', hyp == T(n) - {bfull(n)})
    e4.append({'n': n, 'B((K minus b_n) u K^-) == L_n^-': hyp == T(n) - {bfull(n)}})

# ------------------------------------------------ E4b: infinite targets h^{-1}(F) under affine observers
def type_grammar(alg, carrier, F):
    R = []
    for f, k in SIG:
        for ps in itertools.product(carrier, repeat=k):
            p = alg[f](*ps)
            R.append((('T', p), f, [('T', x) for x in ps]))
            if p in F:
                R.append(('S', f, [('T', x) for x in ps]))
    return R, 'S'

def rand_affine_Zm(mm):
    car = tuple(range(mm))
    c = {f: random.randrange(mm) for f, _ in SIG}
    co = {f: [random.randrange(mm) for _ in range(k)] for f, k in SIG}
    alg = {'a': (lambda v: (lambda: v))(c['a']), 'b': (lambda v: (lambda: v))(c['b']),
           'g': (lambda b0, a1: (lambda p: (b0 + a1 * p) % mm))(c['g'], co['g'][0]),
           'f': (lambda b0, a1, a2: (lambda p, q: (b0 + a1 * p + a2 * q) % mm))(c['f'], co['f'][0], co['f'][1])}
    return alg, car

e4b = []
for trial in range(12):
    mm = random.choice([2, 3, 4])
    alg, car = rand_affine_Zm(mm)
    F = set(random.sample(car, random.randint(1, mm)))
    R, S = type_grammar(alg, car, F)
    # trim unproductive / only realized
    du, _ = untyped_min_sizes(R)
    R = [r for r in R if r[0] in du and all(c in du for c in r[2])]
    if S not in du:
        continue
    t0 = time.perf_counter()
    K, N, P = char_sample(R, S, alg, car)
    st, hr = learner(K, alg)
    dt = time.perf_counter() - t0
    eq, _ = lang_equal_with_reference(st, hr, R, S, SIG)
    th, ta, mu = theta_tau(R, alg)
    rec = {'Z_m': mm, 'F': sorted(F), 'theta': th, 'tau': ta, 'N': N, 'P': P, '#K': len(K),
           '||K||': sum(size(t) for t in K), 'L(B(K))==L (exact)': eq, 'time_s': round(dt, 4)}
    e4b.append(rec); print('E4b', rec)
OUT['E4'] = e4
OUT['E4b'] = e4b
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_learning.json'), 'w') as fh:
    json.dump(OUT, fh, indent=1, default=str)
