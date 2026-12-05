"""Richer heuristic search for exponential families on the residual classes (Sigma_3).
Layered grammars: m<=4 nonterminals per level; rules f(X,Y) with X,Y from the previous level,
earlier nonterminals of the same level, or constants; level-0 nonterminals get random constant sets."""
import sys, os, json, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from treelib import typed_min_sizes, untyped_min_sizes
random.seed(7)
B = (0, 1, 2)
def make(pattern, base, m, n):
    R = [(('C', c), 'c%d' % c, []) for c in B]
    for i in range(m):
        for c in base[i]: R.append((('L', 0, i), 'c%d' % c, []))
    for k in range(1, n + 1):
        for (i, a, b) in pattern:
            def arg(z):
                if z[0] == 'c': return ('C', z[1])
                if z[0] == 'p': return ('L', k - 1, z[1])
                return ('L', k, z[1])
            R.append((('L', k, i), 'f', [arg(a), arg(b)]))
    du, _ = untyped_min_sizes(R)
    return [r for r in R if r[0] in du and all(c in du for c in r[2])]
def search(vals, tries, n=9):
    alg = {'c0': lambda: 0, 'c1': lambda: 1, 'c2': lambda: 2, 'f': lambda x, y: vals[3 * x + y]}
    for _ in range(tries):
        m = random.randint(1, 4)
        base = [random.sample(B, random.randint(1, 3)) for _ in range(m)]
        pattern = []
        for i in range(m):
            for _ in range(random.randint(1, 3)):
                def pick():
                    r = random.random()
                    if r < 0.25: return ('c', random.randrange(3))
                    if r < 0.4 and i > 0: return ('s', random.randrange(i))
                    return ('p', random.randrange(m))
                pattern.append((i, pick(), pick()))
        seq = []
        for nn in (n - 2, n - 1, n):
            R = make(pattern, base, m, nn)
            du, _ = untyped_min_sizes(R); dt, _ = typed_min_sizes(R, alg)
            seq.append((max(du.values()), max(dt.values())))
        if seq[2][1] >= 1.7 * seq[1][1] and seq[1][1] >= 1.7 * seq[0][1] and seq[2][0] <= 6 * n + 12:
            return pattern, base, seq
    return None
res = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_hier.json')))
resid = [v for v, c in res if c is None]
found = []
for v in resid:
    s = search(v, 4000)
    print([v[0:3], v[3:6], v[6:9]], 'FOUND' if s else '-', s if s else '', flush=True)
    if s: found.append((v, s))
print('residual classes searched:', len(resid), 'exponential families found:', len(found))
json.dump(found, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_search_E2.json'), 'w'), default=str)
