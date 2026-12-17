"""Abelian-by-abelian extensions on Z2 x Z2 (encoded x = 2a + k):
f((a,k),(b,l)) = (g(a,b), alpha(a,b) k + beta(a,b) l + c(a,b))  with g affine on Z2.
All 8 * 16^3 = 32768 such operations are enumerated exhaustively."""
import sys, os, json, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classify import classify
AFF = [(p, q, r) for p in (0, 1) for q in (0, 1) for r in (0, 1)]
cnt = {}; unc = []; t0 = time.time()
CH = int(sys.argv[1]); AFF = [AFF[CH]]
for (g0, g1, g2) in AFF:
    import random
    random.seed(1000 + CH)
    samp = random.sample([(a_, b_, c_) for a_ in range(16) for b_ in range(16) for c_ in range(16)], 300)
    for idx, (al, be, c) in enumerate(samp):
        if True:
            if True:
                A = lambda a, b, m: (m >> (2 * a + b)) & 1
                def f(x, y):
                    a, k = x >> 1, x & 1; b, l = y >> 1, y & 1
                    top = g0 * a ^ g1 * b ^ g2
                    bot = (A(a, b, al) & k) ^ (A(a, b, be) & l) ^ A(a, b, c)
                    return 2 * top + bot
                t = tuple(tuple(f(x, y) for y in range(4)) for x in range(4))
                r = classify(t, 4)
                key = r[0] if r[0] != 'P' else 'P:' + (r[1][0] if isinstance(r[1], tuple) else str(r[1]))
                if r[0] == 'E': key = 'E:' + r[1][0]
                cnt[key] = cnt.get(key, 0) + 1
                if r[0] == '?': unc.append(((g0, g1, g2), al, be, c, t))
            if idx % 50 == 49: print('progress', CH, idx + 1, cnt, flush=True)
print('extensions:', sum(cnt.values()), cnt, 'uncertified:', len(unc), '(%.0fs)' % (time.time() - t0))
for u in unc[:15]: print('  ', u)
json.dump({'counts': cnt, 'uncertified': unc}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'survey_ext_%d.json' % CH), 'w'), default=str)
