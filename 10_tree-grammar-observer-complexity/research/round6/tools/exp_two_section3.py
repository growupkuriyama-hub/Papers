"""Sigma_3: two-element conjunctive contexts (conj2.two_section) versus the classifier's
certificates (absolute / relative-only / polynomial)."""
import sys, os, json, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
from conj2 import two_section
from classify import classify
cnt = {}; t0 = time.time()
for vals in itertools.product(range(3), repeat=9):
    t = [list(vals[0:3]), list(vals[3:6]), list(vals[6:9])]
    c = classify(tuple(map(tuple, t)), 3)
    k = c[0] + (':' + c[1][0] if c[0] == 'E' else '') + '/two=%s' % (two_section(t, 3) is not None)
    cnt[k] = cnt.get(k, 0) + 1
print(cnt, '(%.0fs)' % (time.time() - t0))
json.dump(cnt, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'two_section3.json'), 'w'))
