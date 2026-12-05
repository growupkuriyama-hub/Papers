import sys, time, random, itertools, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classify import classify
random.seed(20261206)
out = {'random': {}, 'structured': {}, 'uncertified': []}
def T(f, n): return tuple(tuple(f(x, y) for y in range(n)) for x in range(n))
structured = {
 'Z4 add': T(lambda x, y: (x + y) % 4, 4),
 'Z2^2 add': T(lambda x, y: x ^ y, 4),
 'Z4 mult': T(lambda x, y: (x * y) % 4, 4),
 'Z4 x-y': T(lambda x, y: (x - y) % 4, 4),
 'Z4 x+y+xy': T(lambda x, y: (x + y + x * y) % 4, 4),
 'Z4 x+2xy': T(lambda x, y: (x + 2 * x * y) % 4, 4),
 'Z4 x+y+2xy': T(lambda x, y: (x + y + 2 * x * y) % 4, 4),
 'twisted Z2^2 (a1+b1, a2+b2+a1b2)': T(lambda x, y: ((x >> 1) ^ (y >> 1)) * 2 + ((x & 1) ^ (y & 1) ^ ((x >> 1) & (y & 1))), 4),
 'twisted Z2^2 (a1+b1, a2+b2+a1b1)': T(lambda x, y: ((x >> 1) ^ (y >> 1)) * 2 + ((x & 1) ^ (y & 1) ^ ((x >> 1) & (y >> 1))), 4),
 'max on chain 4': T(max, 4),
 'rectangular band-ish x': T(lambda x, y: x, 4),
 'F4 mult (GF(4))': None,
}
# GF(4) multiplication: elements 0,1,a=2,a^2=3 ; a*a=a^2, a*a^2=1
gf = {(0,): 0}
def gfmul(x, y):
    if x == 0 or y == 0: return 0
    lg = {1: 0, 2: 1, 3: 2}; ex = {0: 1, 1: 2, 2: 3}
    return ex[(lg[x] + lg[y]) % 3]
structured['F4 mult (GF(4))'] = T(gfmul, 4)
structured['F4 x+y (char 2)'] = T(lambda x, y: x ^ y, 4)
structured['F4 x*y + x'] = T(lambda x, y: gfmul(x, y) ^ x, 4)
for name, t in structured.items():
    t0 = time.time(); c = classify(t, 4)
    out['structured'][name] = (c[0], str(c[1])[:120])
    print('%-38s %s %s  (%.1fs)' % (name, c[0], str(c[1])[:90], time.time() - t0), flush=True)
cnt = {}
t0 = time.time()
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
for i in range(N):
    t = tuple(tuple(random.randrange(4) for _ in range(4)) for _ in range(4))
    c = classify(t, 4)
    key = c[0] if c[0] != 'P' else 'P:' + (c[1][0] if isinstance(c[1], tuple) else str(c[1]))
    if c[0] == 'E': key = 'E:' + c[1][0]
    cnt[key] = cnt.get(key, 0) + 1
    if c[0] == '?': out['uncertified'].append(t)
print('random 4-element tables:', N, cnt, '(%.0fs)' % (time.time() - t0))
out['random'] = cnt
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'survey4.json'), 'w'), indent=1, default=str)
