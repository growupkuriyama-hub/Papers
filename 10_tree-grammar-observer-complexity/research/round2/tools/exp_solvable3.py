"""Compare property P/E (classify) with solvability for all 3^9 three-element tables (chunked)."""
import sys, os, json, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classify import classify
from solvable import solvable
CH, NCH = int(sys.argv[1]), int(sys.argv[2])
cnt = {}; bad = []; t0 = time.time()
for i, vals in enumerate(itertools.product(range(3), repeat=9)):
    if i % NCH != CH: continue
    t = (vals[0:3], vals[3:6], vals[6:9])
    c = classify(t, 3)[0]; s = solvable(t, 3)
    key = c + ('/solv' if s else '/nonsolv')
    cnt[key] = cnt.get(key, 0) + 1
    if (c == 'P') != s: bad.append(t)
    if i % 2000 < NCH: print('progress', i, cnt, flush=True)
print('chunk', CH, cnt, 'mismatches:', len(bad), '(%.0fs)' % (time.time() - t0))
json.dump({'counts': cnt, 'mismatches': bad}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'solvable3_%d.json' % CH), 'w'))
