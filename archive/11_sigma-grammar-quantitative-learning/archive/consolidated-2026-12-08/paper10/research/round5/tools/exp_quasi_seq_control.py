"""Control for exp_quasi_seq2: for the solvable four-element quasigroups, no polynomial
g(t1(g(x,y)), t2(g(z,w))) violates the ordered term condition in all orders; also counts the
non-solvable ones that already fail with t1 = t2 = id."""
import sys, os, json, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from solvable import solvable
from latin import latin_squares
from seqab import translations
from seqab2 import seq_order
n = 4; cnt = {}; t0 = time.time()
for t in latin_squares(n):
    s = solvable(t, n); T = sorted(translations(t, n)); fail = False
    idf = tuple(t[t[x][y]][t[z][w]] for x in range(n) for y in range(n) for z in range(n) for w in range(n))
    plain = seq_order(idf, n, 4) is None
    if s:
        for t1 in T:
            for t2 in T:
                f = tuple(t[t1[t[x][y]]][t2[t[z][w]]] for x in range(n) for y in range(n) for z in range(n) for w in range(n))
                if seq_order(f, n, 4) is None: fail = True; break
            if fail: break
    k = 'solvable=%s/plain_fail=%s/any_fail=%s' % (s, plain, fail if s else 'n/a')
    cnt[k] = cnt.get(k, 0) + 1
print(cnt, '(%.0fs)' % (time.time() - t0))
json.dump(cnt, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'quasi_seq4_control.json'), 'w'))
