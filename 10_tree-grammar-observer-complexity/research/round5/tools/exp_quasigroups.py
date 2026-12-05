"""Quasigroup observers (Latin squares, all constants): classification by the general classifier.
n = 4: all 576 squares; n >= 5: random squares (Jacobson-Matthews chain)."""
import sys, os, json, time, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classify import classify
from solvable import solvable
from latin import latin_squares, jm_random
n = int(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 0
rng = random.Random(500 + n)
src = latin_squares(n) if N == 0 else (jm_random(n, 50 * n * n, rng) for _ in range(N))
cnt = {}; unc = []; t0 = time.time()
for i, t in enumerate(src):
    c = classify(t, n); s = solvable(t, n)
    k = c[0] + (':' + c[1][0] if c[0] in 'PE' and isinstance(c[1], tuple) else '') + ('/solv' if s else '/nonsolv')
    cnt[k] = cnt.get(k, 0) + 1
    if c[0] == '?': unc.append(t)
    if i % 50 == 49: print('progress', i + 1, cnt, flush=True)
print('n', n, cnt, 'uncertified', len(unc), '(%.0fs)' % (time.time() - t0))
json.dump({'n': n, 'counts': cnt, 'uncertified': unc}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'quasigroups_%d.json' % n), 'w'))
