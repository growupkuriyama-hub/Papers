"""E6 — minimal description length in a fixed DSL (ours; NOT van de Pol et al.'s grammar).

Int expressions:  a | b | n | c (c in 0..10) | plus(x,y) | mul(c,x) (c in 2..10)
  size(atom)=1, size(plus)=1+sx+sy, size(mul)=2+sx  (the constant is a node).
Int expressions are linear forms alpha*a + beta*b + gamma; we enumerate them symbolically (exact).
Bool expressions: ge(x,y) | eq(x,y) | even(x) | not(p) | and(p,q) | or(p,q), sizes 1+children.
Semantics are compared on the finite domain D = {(a,b): a+b <= NMAX}; the minimal size found is
therefore the minimal size of an expression agreeing with the target on D (<= true minimum).
"""
import json, sys, itertools
import numpy as np
from quantifiers import Q, truth

NMAX = 24
SMAX = 15
INT_MAX_SIZE = 7

dom = [(a, n - a) for n in range(NMAX + 1) for a in range(n + 1)]
DA = np.array([d[0] for d in dom]); DB = np.array([d[1] for d in dom])
BITS = 1 << np.arange(len(dom), dtype=object)

def to_bits(vec):
    v = 0
    for i, x in enumerate(vec):
        if x: v |= (1 << i)
    return v

FULL = (1 << len(dom)) - 1

def enumerate_ints():
    best = {}  # form -> size
    by_size = {s: set() for s in range(1, INT_MAX_SIZE + 1)}
    def add(form, s):
        if form not in best or best[form] > s:
            best[form] = s; by_size[s].add(form)
    add((1, 0, 0), 1); add((0, 1, 0), 1); add((1, 1, 0), 1)
    for c in range(0, 11): add((0, 0, c), 1)
    for s in range(2, INT_MAX_SIZE + 1):
        # mul(c, x): size 2 + sx
        if s - 2 >= 1:
            for f in list(by_size[s - 2]):
                if best[f] != s - 2: continue
                for c in range(2, 11): add((c * f[0], c * f[1], c * f[2]), s)
        for s1 in range(1, s - 1):
            s2 = s - 1 - s1
            if s2 < 1: continue
            for f in list(by_size[s1]):
                if best[f] != s1: continue
                for g in list(by_size[s2]):
                    if best[g] != s2: continue
                    add((f[0] + g[0], f[1] + g[1], f[2] + g[2]), s)
    return best

def main(outpath):
    ints = enumerate_ints()
    forms = list(ints.items())
    print("int forms:", len(forms), flush=True)
    # atoms: ge(x,y), eq(x,y): semantics depend on d = x - y; keep min size per d
    F = np.array([f for f, _ in forms]); S = np.array([s for _, s in forms])
    dbest = {}
    for i in range(len(forms)):
        rest = SMAX - 1 - S[i]
        mask = S <= rest
        if not mask.any(): continue
        D = F[i][None, :] - F[mask]; sz = 1 + S[i] + S[mask]
        for d, z in zip(map(tuple, D), sz):
            if d not in dbest or dbest[d] > z: dbest[d] = int(z)
    print("distinct differences:", len(dbest), flush=True)
    best = {}  # bitvector -> size
    def addb(v, s):
        if v not in best or best[v] > s: best[v] = s
    for d, z in dbest.items():
        val = d[0] * DA + d[1] * DB + d[2]
        addb(to_bits(val >= 0), z); addb(to_bits(val == 0), z)
    for f, s in forms:
        if s + 1 <= SMAX:
            val = f[0] * DA + f[1] * DB + f[2]
            addb(to_bits(val % 2 == 0), s + 1)
    print("atoms:", len(best), flush=True)
    # Boolean closure by size (not, and, or), dynamic programming
    for s in range(2, SMAX + 1):
        layer = {}
        cur = list(best.items())
        bys = {}
        for v, z in cur: bys.setdefault(z, []).append(v)
        for v in bys.get(s - 1, []):
            nv = FULL ^ v
            if nv not in best or best[nv] > s: layer[nv] = min(layer.get(nv, 99), s)
        for s1 in range(1, s - 1):
            s2 = s - 1 - s1
            if s1 > s2: break
            L1 = bys.get(s1, []); L2 = bys.get(s2, [])
            if len(L1) * len(L2) > 4_000_000:
                print(f"skip and/or at size {s} ({s1}+{s2}): {len(L1)}x{len(L2)} too many", flush=True)
                continue
            for x in L1:
                for y in L2:
                    for nv in (x & y, x | y):
                        if (nv not in best or best[nv] > s) and layer.get(nv, 99) > s: layer[nv] = s
        for v, z in layer.items(): addb(v, z)
        print("size", s, "bool vectors:", len(best), flush=True)
    res = {}
    for nm in Q:
        v = to_bits(truth(nm, DA, DB))
        res[nm] = best.get(v, f">{SMAX} (or pruned)")
    print(res)
    json.dump({"NMAX": NMAX, "SMAX": SMAX, "INT_MAX_SIZE": INT_MAX_SIZE, "min_size": res}, open(outpath, "w"), indent=1)

if __name__ == "__main__":
    main(sys.argv[1])
