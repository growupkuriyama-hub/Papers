"""Four-element quasigroups: congruences, solvability, and sequential abelianness of 1_B on all
linear polynomials of arity 3 (a necessary condition)."""
import sys, os, json, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from solvable import solvable, congruences
from latin import latin_squares
from seqab import linear_polys, seq_ok
cnt = {}; ex = None; t0 = time.time(); done = 0
seen = 0
for t in latin_squares(4):
    if solvable(t, 4): continue
    simple = len(list(congruences([list(r) for r in t], 4))) == 1     # only 1_B besides 0_B
    F = linear_polys(t, 4, 3)
    if F is None: k = 'cap'
    else:
        bad = None
        for f in F[frozenset([0, 1, 2])]:
            if seq_ok(f, 4, 3) is None: bad = f; break
        k = 'seq3_fail' if bad else 'seq3_ok'
        if bad and ex is None: ex = (t, bad)
    key = '%s/simple=%s' % (k, simple); cnt[key] = cnt.get(key, 0) + 1
    seen += 1
    if seen % 20 == 0: print('progress', seen, cnt, '%.0fs' % (time.time() - t0), flush=True)
    if seen >= int(sys.argv[1]): break
print('nonsolvable quasigroups examined', seen, cnt, '(%.0fs)' % (time.time() - t0))
json.dump({'counts': cnt, 'example': ex}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'quasi_seq4.json'), 'w'))
