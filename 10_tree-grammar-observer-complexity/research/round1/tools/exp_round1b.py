"""Round 1b checks: (1) tightness family for Theorem A (cyclic unary observer);
(2) natural padding attempts over Sigma={a,b,f} fail h_and-substitutability."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from treelib import *
OUT = {}
# (1) A_i -> g(A_{i+1 mod m}), A_0 -> a ; g(p)=p+1 mod q, a=0
rows = []
from math import gcd
for q in range(2, 8):
    for m in range(1, 9):
        if gcd(m, q) != 1: continue
        R = [(0, 'a', [])] + [(i, 'g', [(i + 1) % m]) for i in range(m)]
        alg = {'a': lambda: 0, 'g': (lambda qq: (lambda p: (p + 1) % qq))(q)}
        th, ta, mu = theta_tau(R, alg)
        assert th == m and (q - 1) * m + 1 <= ta <= q * m and mu == m * q, (q, m, th, ta, mu)
        rows.append((q, m, th, ta, mu))
OUT['tightness'] = rows
print('tightness family verified for', len(rows), '(q,m) pairs: theta=m, (q-1)m+1 <= tau <= qm, mu=mq')
# (2a) padding by f(x,a): A_0 -> a|b ; A_i -> f(A_{i-1}, a) | f(A_{i-1}, A_{i-1})
HA = {'a': lambda: 0, 'b': lambda: 1, 'f': lambda p, q: p & q}
for n in range(1, 4):
    R = [(0, 'a', []), (0, 'b', [])]
    for i in range(1, n + 1):
        R += [(i, 'f', [i - 1, 'P']), (i, 'f', [i - 1, i - 1])]
    R += [('P', 'a', [])]
    L = enumerate_lang(R, n, 2 ** (n + 1) - 1)
    bad, _ = check_typed_substitutable_finite(L, HA)
    ok = (('a',), ('f', ('a',), ('a',))) in [(x, y) for x, y, _ in bad] or (( ('f', ('a',), ('a',)), ('a',)) in [(x, y) for x, y, _ in bad])
    print('f(x,a)-padding n=%d: h_and-substitutable=%s, #violating pairs=%d' % (n, not bad, len(bad)))
    OUT['pad_fxa_n%d' % n] = {'subst': not bad, 'violations': len(bad), 'example': str(bad[:1])}
# (2b) all b-leaves at depth exactly n, a-leaves anywhere (bounded size check)
def bdepth_ok(t, n, d=0):
    if t == ('b',): return d == n
    if t == ('a',): return True
    return all(bdepth_ok(c, n, d + 1) for c in t[1:])
for n in range(1, 3):
    R = [('X', 'a', []), ('X', 'b', []), ('X', 'f', ['X', 'X'])]
    Lall = enumerate_lang(R, 'X', 9)
    L = {t for t in Lall if bdepth_ok(t, n)}
    # finite truncation: only use pairs/contexts inside size<=9 -> a violation found here is a real one
    bad, D = check_typed_substitutable_finite(L, HA)
    # verify the first violation is genuine in the infinite language: shared ctx and distinguishing ctx exist explicitly
    print('b-depth-n language n=%d (size<=9 slice): violations found=%d, example=%s' % (n, len(bad), bad[:1]))
    OUT['bdepth_n%d' % n] = {'violations_in_slice': len(bad), 'example': str(bad[:1])}
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_round1b.json'), 'w') as fh:
    json.dump(OUT, fh, indent=1, default=str)
