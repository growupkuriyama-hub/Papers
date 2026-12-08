"""kappa_D (exact pair abstraction) for the 20 nine-element extensions of exp_ci_ext2.py."""
import sys, os, json, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
from classify import kappa_D
d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'ci_ext2_1.json')))
t0 = time.time(); ks = [str(kappa_D([list(x) for x in r['table']], 9)) for r in d['records']]
print('kappa_D values', {k: ks.count(k) for k in set(ks)}, '(%.0fs)' % (time.time() - t0))
json.dump(ks, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'ci_ext_kappaD.json'), 'w'))
