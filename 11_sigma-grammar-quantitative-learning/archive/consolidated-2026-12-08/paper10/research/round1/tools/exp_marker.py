"""Candidate lower-bound family over Sigma'={a,b,f} (no unary symbol), observer h_and.
L_0={b};  L_k = {f(f(u,v),b): u,v in L_{k-1}}  U  {f(u,a): u in L_{k-1}}.
Exhaustive check of h_and-substitutability of L_n and L_n^- (n<=3)."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from treelib import *
a, b = ('a',), ('b',)
HA = {'a': lambda: 0, 'b': lambda: 1, 'f': lambda p, q: p & q}
TRIV = {'a': lambda: 0, 'b': lambda: 0, 'f': lambda p, q: 0}
def Lk(n):
    L = {b}
    for _ in range(n):
        L = {('f', ('f', u, v), b) for u in L for v in L} | {('f', u, a) for u in L}
    return L
def beta(n):
    t = b
    for _ in range(n):
        t = ('f', ('f', t, t), b)
    return t
def grammar(n):
    R = [(('A', 0), 'b', []), ('Pa', 'a', []), ('Pb', 'b', [])]
    for i in range(1, n + 1):
        R += [(('C', i), 'f', [('A', i - 1), ('A', i - 1)]),
              (('A', i), 'f', [('C', i), 'Pb']), (('A', i), 'f', [('A', i - 1), 'Pa'])]
    return R, ('A', n)
def grammar_minus(n):
    R, _ = grammar(n)
    R = [r for r in R if r[0] != ('A', n) and r[0] != ('C', n)]
    for i in range(1, n + 1):
        R += [(('B', i), 'f', [('A', i - 1), 'Pa'])]
        if i >= 2:
            R += [(('D', i), 'f', [('B', i - 1), ('A', i - 1)]), (('D', i), 'f', [('A', i - 1), ('B', i - 1)]),
                  (('B', i), 'f', [('D', i), 'Pb'])]
    return R, ('B', n)
OUT = []
for n in range(1, 5):
    L = Lk(n); bn = beta(n)
    Lm = L - {bn}
    assert [t for t in L if ev(HA, t) == 1] == [bn]
    R, S = grammar(n); Rm, Sm = grammar_minus(n)
    mx = max(size(t) for t in L)
    assert enumerate_lang(R, S, mx) == L and enumerate_lang(Rm, Sm, mx) == Lm
    th, ta, mu = theta_tau(R, HA); thm, _, _ = theta_tau(Rm, HA)
    row = {'n': n, '|L_n|': len(L), '|beta_n|': size(bn),
           'L_n untyped-subst': not check_typed_substitutable_finite(L, TRIV)[0],
           'L_n h_and-subst': not check_typed_substitutable_finite(L, HA)[0],
           'L_n^- h_and-subst': not check_typed_substitutable_finite(Lm, HA)[0],
           'theta(G)': th, 'theta(G^-)': thm, 'tau(G,h_and)': ta,
           'rules(G),rules(G^-)': (len(R), len(Rm)),
           'nts(G),nts(G^-)': (len({x for x, _, _ in R}), len({x for x, _, _ in Rm}))}
    # learner check
    K, N, P = char_sample(R, S, HA, (0, 1)); st, hr = learner(K, HA)
    row['L(B(K))==L'] = is_finite_lang(st, hr) and multi_start_lang(st, hr, mx) == L
    Km, _, _ = char_sample(Rm, Sm, HA, (0, 1)); st, hr = learner(Km, HA)
    row['L(B(K^-))==L^-'] = is_finite_lang(st, hr) and multi_start_lang(st, hr, mx) == Lm
    HX = {'a': lambda: 0, 'b': lambda: 1, 'f': lambda p, q: p ^ q}
    row['L_n^- h_xor-subst'] = not check_typed_substitutable_finite(Lm, HX)[0]
    OUT.append(row); print(row)
for n in range(5, 13):
    R, S = grammar(n); Rm, Sm = grammar_minus(n)
    th, ta, _ = theta_tau(R, HA); thm, _, _ = theta_tau(Rm, HA)
    assert ta == 2 ** (n + 2) - 3 and th == 4 * n - 1 and thm == 4 * n - 1, (n, th, ta, thm)
    OUT.append({'n': n, 'theta': th, 'theta^-': thm, 'tau': ta})
print('n=5..12: theta = 4n-1 (both grammars), tau = 2^(n+2)-3 verified')
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_marker.json'), 'w') as fh:
    json.dump(OUT, fh, indent=1, default=str)
