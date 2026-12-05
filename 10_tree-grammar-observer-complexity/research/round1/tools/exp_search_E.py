"""Heuristic search for exponential typed-representative families in algebras WITHOUT a
conjunctive context and without a P-certificate (the 27 residual orbits), plus control runs on
conjunctive algebras (where exponential growth must be found).  Periodic layered grammars:
m nonterminals per level, each with 1-3 rules f(X,Y) with X,Y in previous level or constants."""
import sys, os, json, random, itertools, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from treelib import typed_min_sizes, untyped_min_sizes
random.seed(20261205)
B = (0, 1, 2)
def tau_theta(rules, alg):
    du, _ = untyped_min_sizes(rules); dt, _ = typed_min_sizes(rules, alg)
    return max(du.values()), max(dt.values())
def family(pattern, m, n):
    R = [(('C', c), 'c%d' % c, []) for c in B]
    for c in B:
        for i in range(m): R.append((('L', 0, i), 'c%d' % c, [])) if (i + c) % 2 == 0 or i == 0 else None
    for k in range(1, n + 1):
        for (i, a, b) in pattern:
            arg = lambda z: ('C', z[1]) if z[0] == 'c' else ('L', k - 1, z[1])
            R.append((('L', k, i), 'f', [arg(a), arg(b)]))
    return R
def search(vals, tries=1500, n=9):
    alg = {'c0': lambda: 0, 'c1': lambda: 1, 'c2': lambda: 2, 'f': lambda x, y: vals[3 * x + y]}
    best = None
    for _ in range(tries):
        m = random.randint(1, 3)
        pattern = []
        for i in range(m):
            for _ in range(random.randint(1, 3)):
                pick = lambda: ('c', random.randrange(3)) if random.random() < 0.3 else ('l', random.randrange(m))
                pattern.append((i, pick(), pick()))
        seq = []
        for nn in (n - 2, n - 1, n):
            R = family(pattern, m, nn)
            # restrict to productive part
            du, _ = untyped_min_sizes(R)
            R = [r for r in R if r[0] in du and all(c in du for c in r[2])]
            th, ta = tau_theta(R, alg)
            seq.append((th, ta))
        if seq[2][1] >= 1.8 * seq[1][1] and seq[1][1] >= 1.8 * seq[0][1] and seq[2][0] <= 4 * n + 10:
            return pattern, seq
    return None
res = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_ranking.json')))
resid = [v for v, r in res['unresolved_with_ranking'] if r is None]
found = []
for v in resid:
    s = search(v)
    if s: found.append((v, s)); print('EXPONENTIAL candidate:', [v[0:3], v[3:6], v[6:9]], s)
print('residual orbits searched:', len(resid), '; exponential families found:', len(found))
# controls: conjunctive algebras (min, multiplication mod 3) must be detected
for name, f in [('min', min), ('x*y mod 3', lambda x, y: x * y % 3)]:
    vals = [f(x, y) for x in B for y in B]
    print('control', name, 'found exponential family:', search(vals) is not None)
json.dump({'residual': len(resid), 'found': found}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_search_E.json'), 'w'), default=str)
