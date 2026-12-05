"""Round 1d: data dichotomy over Sigma'={a,b,f}.
Role lemma conditions (syntactic):
 (D') no two distinct rules have the same right-hand side (symbol + child nonterminals);
 (R)  two distinct rules with the same lhs and symbol differ in >= 2 argument positions.
Base families for AND (0,0,0), NAND (0,0,1), x&~y (0,1,0); others by
 complement (swap letters a<->b, negate values): (al,be,ga)->(~al,~be,~ga)
 mirror (swap children of f):                    (al,be,ga)->(be,al,ga)."""
import sys, os, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from treelib import *

def F(al, be, ga):
    return lambda x, y: ((x ^ al) & (y ^ be)) ^ ga

def base(kind, n):
    R = [('A0', 'b', []), ('Pa', 'a', [])]
    A = lambda k: 'A0' if k == 0 else ('A', k)
    for k in range(1, n + 1):
        if kind == 'AND':      # B=f(f(u,v),b), S=f(u,a)
            R += [(('C', k), 'f', [A(k-1), A(k-1)]), (A(k), 'f', [('C', k), 'A0']), (A(k), 'f', [A(k-1), 'Pa'])]
        elif kind == 'NAND':   # B=f(f(u,v),b), S=f(b,f(u,a))
            R += [(('C', k), 'f', [A(k-1), A(k-1)]), (('E', k), 'f', [A(k-1), 'Pa']),
                  (A(k), 'f', [('C', k), 'A0']), (A(k), 'f', ['A0', ('E', k)])]
        elif kind == 'ANDNOT': # B=f(u,f(b,v)), S=f(a,u)
            R += [(('N', k), 'f', ['A0', A(k-1)]), (A(k), 'f', [A(k-1), ('N', k)]), (A(k), 'f', ['Pa', A(k-1)])]
    return R, A(n)

BASE = {(0, 0, 0): 'AND', (0, 0, 1): 'NAND', (0, 1, 0): 'ANDNOT'}
def swap_letters(R):
    sw = {'a': 'b', 'b': 'a'}
    return [(x, sw.get(f, f), ch) for x, f, ch in R]
def mirror(R):
    return [(x, f, list(reversed(ch))) for x, f, ch in R]
def family(params, n):
    """returns grammar for op params by applying symmetries to a base family"""
    for comp in (0, 1):
        for mir in (0, 1):
            p = params
            if mir: p = (p[1], p[0], p[2])
            if comp: p = (1 - p[0], 1 - p[1], 1 - p[2])
            if p in BASE:
                R, S = base(BASE[p], n)
                if comp: R = swap_letters(R)
                if mir: R = mirror(R)
                return R, S, BASE[p], comp, mir
    raise ValueError(params)

def role_conditions(R):
    rhs = {}
    for x, f, ch in R:
        key = (f, tuple(ch))
        if key in rhs and rhs[key] != x:
            return False, 'D\' fails %s' % (key,)
        rhs[key] = x
    for (x1, f1, c1), (x2, f2, c2) in itertools.combinations(R, 2):
        if x1 == x2 and f1 == f2 and (c1 != c2):
            if sum(1 for i in range(len(c1)) if c1[i] != c2[i]) < 2:
                return False, 'R fails %s %s' % (c1, c2)
    return True, ''

TRIV = {'a': lambda: 0, 'b': lambda: 0, 'f': lambda p, q: 0}
OUT = []
for params in itertools.product((0, 1), repeat=3):
    alg = {'a': lambda: 0, 'b': lambda: 1, 'f': F(*params)}
    row = {'op(al,be,ga)': params}
    for n in range(1, 4):
        R, S, kind, comp, mir = family(params, n)
        ok, msg = role_conditions(R)
        assert ok, (params, n, msg)
        L = enumerate_lang(R, S, 2 ** (n + 3))
        mx = max(size(t) for t in L)
        assert mx < 2 ** (n + 3)
        assert enumerate_lang(R, S, mx + 6) == L          # finite and fully enumerated
        assert not check_typed_substitutable_finite(L, TRIV)[0]
        vals = {}
        for t in L:
            vals.setdefault(ev(alg, t), []).append(t)
        rare = min(vals, key=lambda v: min(size(t) for t in vals[v]))
        # the value whose least tree is largest:
        rv = max(vals, key=lambda v: min(size(t) for t in vals[v]))
        minrare = min(size(t) for t in vals[rv])
        Lm = {t for t in L if ev(alg, t) != rv}
        assert not check_typed_substitutable_finite(Lm, alg)[0]
        th, ta, mu = theta_tau(R, alg)
        row['n=%d' % n] = {'base': kind, 'complement': comp, 'mirror': mir, '|L|': len(L),
                           'rare value': rv, '#rare trees': len(vals[rv]), 'min rare size': minrare,
                           'theta': th, 'rules': len(R)}
        assert len(vals[rv]) == 1 and minrare == 2 ** (n + 2) - 3, row
    for n in range(4, 11):
        R, S, kind, comp, mir = family(params, n)
        assert role_conditions(R)[0]
        th, ta, mu = theta_tau(R, alg)
        assert ta >= 2 ** (n + 2) - 3 and th <= 8 * n - 5, (params, n, th, ta)
        row['n=%d' % n] = {'theta': th, 'tau': ta, 'rules': len(R)}
    OUT.append(row)
    print(params, BASE.get(params, ''), {k: (v.get('theta'), v.get('min rare size', v.get('tau'))) for k, v in row.items() if k.startswith('n=')})
print('all 8 non-affine ops: role conditions, substitutability (n<=3 exhaustive), unique rare tree of size 2^(n+2)-3, theta<=8n-5 (n<=10)')
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_dichotomy.json'), 'w') as fh:
    json.dump(OUT, fh, indent=1, default=str)
