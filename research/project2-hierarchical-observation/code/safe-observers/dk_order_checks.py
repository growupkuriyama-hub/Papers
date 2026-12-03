"""Checks for 15 (D_2). EXPERIMENT ONLY.
(1) Cg('(]','('): rewriting '(]' -> '(' ; every live word (factor of a Dyck
    word) is its own normal form, so two distinct live words never share a
    normal form. Checked for all words over ()[] of length <= 8.
(2) Rec with the untyped height observer and with the typed syntactic
    observer (reduced form, zero) produce identical rule sets on samples
    (dominance theorem L1 + Rec-optimality of the untyped observer)."""
import itertools, sys
sys.path.insert(0, ".")
from hier_lib import dyck_reduce, bic_of
A = "()[]"
def nf(w):
    while "(]" in w: w = w.replace("(]", "(")
    return w
seen = {}; coll = 0; live_cnt = 0
for n in range(0, 9):
    for t in itertools.product(A, repeat=n):
        w = "".join(t)
        if dyck_reduce(w) is not None:
            live_cnt += 1
            k = nf(w)
            if k != w: coll += 1
            if k in seen and seen[k] != w: coll += 1
            seen.setdefault(k, w)
print(f"(1) live words <= 8: {live_cnt}, violations: {coll}")
def unit_rules(K, o):
    from collections import defaultdict
    ctx = defaultdict(set)
    for w in K:
        for i in range(len(w)):
            for j in range(i+1, len(w)+1):
                ctx[w[i:j]].add((w[:i], w[j:]))
    F = sorted(ctx)
    return {(x, y) for x in F for y in F if x != y and o(x) == o(y) and ctx[x] & ctx[y]}
h = lambda w: bic_of(w, "([", ")]")
eta = lambda w: dyck_reduce(w)  # None = zero
samples = [["()", "[]", "(())", "([])", "[()]", "()[]", "[][]"],
           ["([])[]", "[()()]", "(([]))", "[]()"], ["(]", "()"]]
for K in samples:
    K = [w for w in K if dyck_reduce(w) == ("", "")]
    print("(2) sample", K, "identical unit rules:", unit_rules(K, h) == unit_rules(K, eta))
