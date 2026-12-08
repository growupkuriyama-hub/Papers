"""All labeled semigroups of order <= 4: property P (classifier) versus
(a) every idempotent lies in the minimal ideal, (b) eSe is a group for every idempotent e."""
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classify import classify
from semigroups import semigroups
from sgprops import idempotents_in_min_ideal, local_group
out = {}
for n in (1, 2, 3, 4):
    cnt = {}
    for t in semigroups(n):
        c = classify(t, n)[0]; a = idempotents_in_min_ideal(t, n); b = local_group(t, n)
        k = '%s/minideal=%s/LG=%s' % (c, a, b); cnt[k] = cnt.get(k, 0) + 1
    out[n] = cnt; print(n, cnt, flush=True)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'semigroup_char.json'), 'w'))
