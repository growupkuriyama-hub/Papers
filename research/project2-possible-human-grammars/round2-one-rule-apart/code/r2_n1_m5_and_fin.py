#!/usr/bin/env python3
"""(a) Implementation 1 at m=5 for CORE and ALL (verb projections only).
(b) Finite unindexed lexicon G_fin: n_x := N_x, v_x := (S\\N_x)/S, w_x := S\\N_x (x in {a,b}).
    Under CORE rules, list all strings of the regular set n^m v^(m-1) w (m<=6) that are derivable to S,
    and compare with the cross-serial matching set {n_x1..n_xm v_x1..v_x(m-1) w_xm}."""
import itertools, sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r2_n1_trees import gen, RULESETS, combine, proj_V, av213
from r2_a1_cost import formula_cost
out = {}
for name in ('CORE', 'ALL'):
    L = gen(5, RULESETS[name]); P = {proj_V(s) for s in L}
    A = {p for p in itertools.permutations(range(1, 6)) if av213(p)}
    S = {p for p in itertools.permutations(range(1, 6)) if formula_cost(p) is not None}
    cross = tuple([('N', i) for i in range(1, 6)] + [('V', i) for i in range(1, 6)])
    out['m5_'+name] = dict(n_orders=len(L), n_proj=len(P), proj_eq_Av213=P == A, proj_eq_Sep=P == S, cross_serial_in=cross in L)
    print('m=5', name, out['m5_'+name], flush=True)
def cat(tok):
    k, x = tok
    if k == 'n': return (('N'+x, tok), ())
    if k == 'v': return (('S', tok), (('/', 'S', tok), ('\\', 'N'+x, tok)))
    return (('S', tok), (('\\', 'N'+x, tok),))
def derivable(s, rules):
    n = len(s); cell = {}
    for i, t in enumerate(s): cell[(i, i+1)] = {cat(t)}
    for ln in range(2, n+1):
        for i in range(n-ln+1):
            j = i+ln; acc = set()
            for k in range(i+1, j):
                for c1 in cell[(i, k)]:
                    for c2 in cell[(k, j)]:
                        for c, dep, r in combine(c1, c2, rules): acc.add(c)
            cell[(i, j)] = acc
    return any(c[0][0] == 'S' and not c[1] for c in cell[(0, n)])
for m in range(1, 7):
    good = extra = missing = 0; ex = None
    for xs in itertools.product('ab', repeat=m):
        for ys in itertools.product('ab', repeat=m):
            s = tuple(('n', x) for x in xs) + tuple(('v', y) for y in ys[:-1]) + (('w', ys[-1]),)
            d = derivable(s, RULESETS['CORE']); match = (xs == ys)
            if d and match: good += 1
            elif d and not match:
                extra += 1; ex = ex or s
            elif match and not d: missing += 1
    out[f'fin_m{m}'] = dict(derivable_and_matching=good, derivable_not_matching=extra, matching_not_derivable=missing, example_extra=str(ex))
    print('G_fin CORE m=%d' % m, out[f'fin_m{m}'], flush=True)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'r2_n1_m5_and_fin.json'), 'w'), indent=1)
