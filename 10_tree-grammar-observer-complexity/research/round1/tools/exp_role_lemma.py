"""Randomized test of the role lemma: random productive acyclic RTGs satisfying
(D') distinct rules have distinct right-hand sides and (R) same lhs+symbol rules
differ in >=2 positions; check exact (untyped) substitutability of the finite
language.  Also n=4 exhaustive check of the dichotomy families."""
import sys, os, random, itertools, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from treelib import *
from exp_dichotomy import family, role_conditions, F, TRIV
random.seed(20261205)
SIG = {'a': 0, 'b': 0, 'g': 1, 'f': 2, 'k': 3}
tested = viol = 0
for trial in range(3000):
    m = random.randint(2, 6)
    R = []
    for x in range(m):          # acyclic: children have larger index -> finite language
        for _ in range(random.randint(1, 3)):
            f = random.choice(list(SIG))
            k = SIG[f]
            if k and x == m - 1: continue
            R.append((x, f, [random.randrange(x + 1, m) for _ in range(k)] if k else []))
    du, _ = untyped_min_sizes(R)
    R = [r for r in R if r[0] in du and all(c in du for c in r[2])]
    R = list({(x, f, tuple(c)): (x, f, c) for x, f, c in R}.values())
    if 0 not in du or not role_conditions(R)[0]:
        continue
    L = enumerate_lang(R, 0, 40)
    if not L or max(size(t) for t in L) > 30 or len(L) > 3000:
        continue
    tested += 1
    if check_typed_substitutable_finite(L, {s: (lambda *a: 0) for s in SIG})[0]:
        viol += 1
print('role lemma random test: grammars satisfying (D'') and (R):', tested, 'non-substitutable:', viol)
ex = []
for params in itertools.product((0, 1), repeat=3):
    if params[0] ^ 0 == 2: pass
    R, S, kind, comp, mir = family(params, 4)
    L = enumerate_lang(R, S, 2 ** 7)
    alg = {'a': lambda: 0, 'b': lambda: 1, 'f': F(*params)}
    vals = {}
    for t in L: vals.setdefault(ev(alg, t), []).append(t)
    rv = max(vals, key=lambda v: min(size(t) for t in vals[v]))
    ok1 = not check_typed_substitutable_finite(L, TRIV)[0]
    ok2 = not check_typed_substitutable_finite({t for t in L if ev(alg, t) != rv}, alg)[0]
    ex.append((params, len(L), ok1, ok2, len(vals[rv]), min(size(t) for t in vals[rv])))
    print('n=4', params, kind, '|L|=%d subst=%s L^- subst=%s #rare=%d minrare=%d' % ex[-1][1:])
json.dump({'role_lemma_random': {'tested': tested, 'violations': viol}, 'n4': ex},
          open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_role_lemma.json'), 'w'), indent=1)
