"""Four-element tables: compare classify (P/E/?) with solvability on three samples:
 'random'  : uniform random tables;
 'over2x2' : random tables compatible with {{0,1},{2,3}} whose quotient is an affine 2-element op;
 'over3'   : random tables compatible with {{0,1},{2},{3}} whose quotient is a solvable 3-element op."""
import sys, os, json, time, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classify import classify
from solvable import solvable
CH = int(sys.argv[1]); N = int(sys.argv[2]); kind = sys.argv[3]
random.seed(4242 + CH)
aff2 = [tuple(tuple((a * x + b * y + c) % 2 for y in range(2)) for x in range(2))
        for a in range(2) for b in range(2) for c in range(2)]
solv3 = [t for t in (tuple(tuple(v[3 * i:3 * i + 3]) for i in range(3)) for v in itertools.product(range(3), repeat=9))
         if solvable(t, 3)] if kind == 'over3' else None
def sample():
    if kind == 'random':
        return tuple(tuple(random.randrange(4) for _ in range(4)) for _ in range(4))
    if kind == 'over2x2':
        q = random.choice(aff2)      # class of x is x>>1
        return tuple(tuple(2 * q[x >> 1][y >> 1] + random.randrange(2) for y in range(4)) for x in range(4))
    q = random.choice(solv3)         # classes: {0,1}->0, 2->1, 3->2
    c = [0, 0, 1, 2]; rep = {0: [0, 1], 1: [2], 2: [3]}
    return tuple(tuple(random.choice(rep[q[c[x]][c[y]]]) for y in range(4)) for x in range(4))
cnt = {}; bad = []; t0 = time.time()
for i in range(N):
    t = sample(); c = classify(t, 4)[0]; s = solvable(t, 4)
    key = c + ('/solv' if s else '/nonsolv'); cnt[key] = cnt.get(key, 0) + 1
    if (c == 'P') != s: bad.append(t)
    if i % 100 == 99: print('progress', i + 1, cnt, flush=True)
print(kind, 'chunk', CH, 'N', N, cnt, 'mismatches:', len(bad), '(%.0fs)' % (time.time() - t0))
json.dump({'kind': kind, 'counts': cnt, 'mismatches': bad}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'solvable4_%s_%d.json' % (kind, CH)), 'w'))
