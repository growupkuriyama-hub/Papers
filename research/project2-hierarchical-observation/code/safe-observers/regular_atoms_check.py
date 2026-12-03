"""EXPERIMENT ONLY (exact for the listed words). L = {(), []}* (regular).
Minimal DFA: 0 (start, accepting), 1 (after '('), 2 (after '['), 3 (dead).
Residual languages of 0,1,2 are L, )L, ]L: pairwise disjoint and nonempty.
Hence two words x,y share a context iff f_x(p) = f_y(p) != 3 for some state
p in {0,1,2} (all reachable), and D(x) = D(y) iff f_x = f_y on {0,1,2}.
We check all words of length 1..10: (a) a conflicting pair exists,
(b) no conflicting pair has equal untyped height h."""
import itertools, sys
sys.path.insert(0, ".")
from hier_lib import bic_of
T = {(0, "("): 1, (0, "["): 2, (1, ")"): 0, (2, "]"): 0}
def f(w):
    out = []
    for p in (0, 1, 2):
        q = p
        for ch in w:
            q = T.get((q, ch), 3) if q != 3 else 3
        out.append(q)
    return tuple(out)
h = lambda w: bic_of(w, "([", ")]")
from collections import defaultdict
groups = defaultdict(set)  # (h, f) pairs present
reps = {}
for n in range(1, 11):
    for t in itertools.product("()[]", repeat=n):
        w = "".join(t); key = (h(w), f(w)); groups[h(w)].add(f(w)); reps.setdefault(key, w)
def conflict(fx, fy):
    share = any(fx[p] == fy[p] != 3 for p in range(3))
    return share and fx != fy
ex = None
allf = {fx for s in groups.values() for fx in s}
for fx, fy in itertools.combinations(allf, 2):
    if conflict(fx, fy): ex = (fx, fy); break
viol = [(hv, fx, fy) for hv, fs in groups.items() for fx, fy in itertools.combinations(fs, 2) if conflict(fx, fy)]
print("conflicting pair of transformations exists:", ex is not None, ex)
print("conflicting pairs with equal h (words <= 10):", len(viol), viol[:3])
print("h('(]') =", h("(]"), "; f('(]') =", f("(]"), "(dead iff all 3)")
