"""Non-solvable four-element quasigroups: search for a 4-ary linear polynomial
pi = t0(g(t1(g(x,y)), t2(g(z,w)))) (t_i translations) violating the ordered term condition in
every order of its variables; record the congruences of each quasigroup."""
import sys, os, json, time, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from solvable import solvable, congruences
from latin import latin_squares
from seqab import translations
from seqab2 import seq_order
n = 4; cnt = {}; examples = []; t0 = time.time()
for t in latin_squares(n):
    if solvable(t, n): continue
    congs = [sorted(map(sorted, P)) for P, _ in congruences([list(r) for r in t], n) if len(P) > 1]
    T = sorted(translations(t, n))
    witness = None
    for t1 in T:
        for t2 in T:
            f = tuple(t[t1[t[x][y]]][t2[t[z][w]]] for x in range(n) for y in range(n) for z in range(n) for w in range(n))
            if seq_order(f, n, 4) is None: witness = (t1, t2); break
        if witness: break
    key = ('fail' if witness else 'nofail') + '/congs=%d' % len(congs)
    cnt[key] = cnt.get(key, 0) + 1
    if witness and len(examples) < 5: examples.append({'table': t, 't1': witness[0], 't2': witness[1], 'nontrivial_congruences': congs})
print('non-solvable 4-element quasigroups:', cnt, '(%.0fs)' % (time.time() - t0))
json.dump({'counts': cnt, 'examples': examples}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'quasi_seq4_v2.json'), 'w'))
