"""Boundary survey: one-entry perturbations of P (affine / twisted) 4-element tables.
Every perturbed table is classified by classify.classify; '?' tables are recorded."""
import sys, time, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classify import classify
def T(f, n): return tuple(tuple(f(x, y) for y in range(n)) for x in range(n))
bases = {
 'Z4 x+y': T(lambda x, y: (x + y) % 4, 4),
 'Z4 x+3y+1': T(lambda x, y: (x + 3 * y + 1) % 4, 4),
 'Z2^2 x^y': T(lambda x, y: x ^ y, 4),
 'Z2^2 Ax^y (A swaps coords)': T(lambda x, y: (((x & 1) << 1) | (x >> 1)) ^ y, 4),
 'twisted (a1+b1, a2+b2+a1b2)': T(lambda x, y: ((x >> 1) ^ (y >> 1)) * 2 + ((x & 1) ^ (y & 1) ^ ((x >> 1) & (y & 1))), 4),
 'Z4 x+2xy+y': T(lambda x, y: (x + y + 2 * x * y) % 4, 4),
}
CH = int(sys.argv[1]); names = sorted(bases)
name = names[CH]; base = bases[name]
cnt = {}; unc = []; t0 = time.time()
for i in range(4):
    for j in range(4):
        for v in range(4):
            if v == base[i][j]: continue
            t = tuple(tuple((v if (a, b) == (i, j) else base[a][b]) for b in range(4)) for a in range(4))
            c = classify(t, 4)
            key = c[0] + ':' + (c[1][0] if c[0] in 'EP' and isinstance(c[1], tuple) else '')
            cnt[key] = cnt.get(key, 0) + 1
            if c[0] == '?': unc.append(t)
    print('progress', name, i, cnt, flush=True)
print('base', name, 'perturbations: 48', cnt, 'uncertified:', len(unc), '(%.0fs)' % (time.time() - t0))
json.dump({'base': name, 'counts': cnt, 'uncertified': unc},
          open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'survey_perturb_%d.json' % CH), 'w'), indent=1)
