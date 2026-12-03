"""EXPERIMENT ONLY. For Pal and a pair (x,y), build the classes of the
congruence Cg(x,y) restricted to words of length <= NMAX (edges = replace one
occurrence of x by y or y by x, staying within the bound), and look for two
distinct related words p,q that share a context (u,v) with |u|,|v| <= C.
A hit is a genuine conflict (the relation found is genuine). No hit proves
nothing: chains through longer words are not explored."""
import itertools, sys
from collections import defaultdict
ispal = lambda w: w == w[::-1]
def words(n): return ["".join(t) for k in range(0, n+1) for t in itertools.product("ab", repeat=k)]
def classes(x, y, NMAX):
    W = words(NMAX); idx = {w: i for i, w in enumerate(W)}
    parent = list(range(len(W)))
    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]; i = parent[i]
        return i
    for w in W:
        for a, b in ((x, y), (y, x)):
            st = w.find(a)
            while st != -1:
                w2 = w[:st] + b + w[st+len(a):]
                if len(w2) <= NMAX:
                    ri, rj = find(idx[w]), find(idx[w2])
                    if ri != rj: parent[ri] = rj
                st = w.find(a, st + 1)
    cl = defaultdict(list)
    for w in W: cl[find(idx[w])].append(w)
    return [c for c in cl.values() if len(c) > 1]
C = 4
ctx = words(C)
for x, y, N in [("ab", "baa", 9), ("a", "babb", 9), ("ab", "aabb", 9)]:
    cls = classes(x, y, N); hit = None
    for c in cls:
        live = [w for w in c if w]
        for p, q in itertools.combinations(live, 2):
            for u in ctx:
                for v in ctx:
                    if ispal(u + p + v) and ispal(u + q + v): hit = (p, q, u, v); break
                if hit: break
            if hit: break
        if hit: break
    print(f"Cg({x},{y}) up to length {N}: nontrivial classes {len(cls)}, conflict found: {hit}")
    sys.stdout.flush()
