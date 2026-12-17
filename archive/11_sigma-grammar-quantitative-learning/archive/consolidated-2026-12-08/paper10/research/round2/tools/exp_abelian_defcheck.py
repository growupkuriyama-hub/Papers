"""Agreement of solvable.abelian (Delta characterization) with solvable.abelian_M (the definition
of the term condition via M(theta,theta)) on all congruences of all three-element tables and on
the stored four-element samples."""
import sys, os, json, itertools, glob, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from solvable import congruences, abelian, abelian_M
t0 = time.time(); c3 = {'checked': 0, 'disagree': 0}
for vals in itertools.product(range(3), repeat=9):
    tab = [list(vals[0:3]), list(vals[3:6]), list(vals[6:9])]
    for P, cls in list(congruences(tab, 3)):
        c3['checked'] += 1
        if abelian(tab, 3, cls) != abelian_M(tab, 3, cls): c3['disagree'] += 1
print('three-element:', c3, '(%.0fs)' % (time.time() - t0), flush=True)
import random; random.seed(77); c4 = {'checked': 0, 'disagree': 0}
aff2 = [tuple(tuple((a * x + b * y + c) % 2 for y in range(2)) for x in range(2)) for a in range(2) for b in range(2) for c in range(2)]
for i in range(1500):
    if i % 2: tab = [[random.randrange(4) for _ in range(4)] for _ in range(4)]
    else:
        q = random.choice(aff2); tab = [[2 * q[x >> 1][y >> 1] + random.randrange(2) for y in range(4)] for x in range(4)]
    for P, cls in list(congruences(tab, 4)):
        c4['checked'] += 1
        if abelian(tab, 4, cls) != abelian_M(tab, 4, cls): c4['disagree'] += 1
print('four-element samples:', c4, '(%.0fs)' % (time.time() - t0))
json.dump({'three': c3, 'four': c4}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'abelian_defcheck.json'), 'w'))
