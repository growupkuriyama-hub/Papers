"""Two-element conjunctive contexts for the 20 nine-element extensions of exp_ci_ext2.py."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from conj2 import two_section
d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'ci_ext2_1.json')))
res = [two_section([list(x) for x in r['table']], 9) for r in d['records']]
print('instances', len(res), 'with a two-element context', sum(r is not None for r in res))
json.dump([str(r) for r in res], open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'ci_ext_sections.json'), 'w'))
