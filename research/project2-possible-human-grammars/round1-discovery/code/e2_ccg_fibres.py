#!/usr/bin/env python3
"""E2: pure first-order CCG over a chain (natural order of dominance 1..n).

Word k<n: X_k |d_k X_{k+1}; word n: X_n.  A constituent [i..j] (j<n) has category X_i |d_j X_{j+1};
[i..n] has category X_i.  Node ([i..k],[k+1..j]): functor = left (command-higher) part, slash d_k.
 j == n            -> application  ('>' if d_k == '/', '<' otherwise)
 j <  n, d_j==d_k  -> harmonic composition ('>B' or '<B')
 j <  n, d_j!=d_k  -> crossed composition  ('>Bx' if d_k == '/', '<Bx' otherwise)
Functor precedes argument iff d_k == '/'.
G(d,R) = set of word orders derivable with slash vector d using only rules in R.
"""
import itertools, json, os, sys
from functools import lru_cache

RULES = ['>', '<', '>B', '<B', '>Bx', '<Bx']

def rule_of(dk, dj, j, n):
    if j == n:
        return '>' if dk == '/' else '<'
    if dk == dj:
        return '>B' if dk == '/' else '<B'
    return '>Bx' if dk == '/' else '<Bx'

def gen(d, R, n):
    R = frozenset(R)
    @lru_cache(None)
    def G(i, j):
        if i == j:
            return frozenset([(i,)])
        res = set()
        for k in range(i, j):
            r = rule_of(d[k-1], d[j-1] if j < n else None, j, n)
            if r not in R: continue
            for L in G(i, k):
                for Rt in G(k+1, j):
                    res.add(L+Rt if d[k-1] == '/' else Rt+L)
        return frozenset(res)
    return G(1, n)

def ides(pi):
    n = len(pi); pos = {x: p for p, x in enumerate(pi)}
    return tuple('/' if pos[k] < pos[k+1] else '\\' for k in range(1, n))

def separable(pi):
    def cont(p, pat):
        for idx in itertools.combinations(range(len(p)), len(pat)):
            sub = [p[i] for i in idx]; o = sorted(sub)
            if tuple(o.index(x)+1 for x in sub) == pat: return True
        return False
    return not (cont(pi, (2,4,1,3)) or cont(pi, (3,1,4,2)))

def s(pi): return ''.join(map(str, pi))

def main():
    out = {}
    # 1. gap-sign invariance check and fibre sizes, all rules
    for n in range(2, 8):
        allR = set(RULES)
        fib = {}
        union = set()
        for d in itertools.product('/\\', repeat=n-1):
            g = gen(d, allR, n)
            for pi in g:
                assert ides(pi) == d, ("gap-sign invariance FAILED", d, pi)
            fib[''.join(d)] = len(g)
            union |= g
        sep_n = {p for p in itertools.permutations(range(1, n+1)) if n > 7 or separable(p)}
        assert union == sep_n, "union != Sep"
        # fibre = Sep ∩ IDes^{-1}(d)
        for d in itertools.product('/\\', repeat=n-1):
            assert fib[''.join(d)] == sum(1 for p in sep_n if ides(p) == d)
        out[f"fibres_n{n}"] = fib
        print(n, "invariance OK; union == Sep (", len(union), "); fibre sizes:", sorted(fib.values(), reverse=True))
    # 2. n=4 fibres explicitly
    n = 4
    lab = {1: 'Dem', 2: 'Num', 3: 'A', 4: 'N'}
    print("\nn=4 fibres (all rules):")
    for d in itertools.product('/\\', repeat=3):
        g = gen(d, set(RULES), 4)
        print(''.join(d), sorted(s(p) for p in g))
    # 3. Shupamem test: exists box D and rule set R with union_{d in D} G(d,R) == SHU ?
    SHU = set(itertools.permutations(range(1, 5))) - {(1,4,2,3), (4,1,2,3), (2,4,1,3), (4,2,1,3), (3,1,4,2)}
    assert len(SHU) == 19
    hits = []; best = None
    boxes = [dict(zip(range(3), b)) for b in itertools.product(['/', '\\', '/\\'], repeat=3)]
    for b in itertools.product(['/', '\\', '/\\'], repeat=3):
        for m in range(0, 64):
            R = {RULES[t] for t in range(6) if m >> t & 1}
            U = set()
            for d in itertools.product(*[list(x) for x in b]):
                U |= gen(d, R, 4)
            if U == SHU: hits.append((b, sorted(R)))
            sd = len(U ^ SHU)
            if best is None or sd < best[0]: best = (sd, b, sorted(R), sorted(s(p) for p in U - SHU), sorted(s(p) for p in SHU - U))
    print("\nShupamem exact representations (box, rules):", hits)
    print("closest (symmetric difference size, box, rules, overgen, undergen):", best)
    out["shupamem_exact"] = [[list(b), R] for b, R in hits]
    out["shupamem_closest"] = [best[0], list(best[1]), best[2], best[3], best[4]]
    # 4. which single-lexicon (d,R) give exactly one order? (rigid-order grammars)
    rigid = {}
    for d in itertools.product('/\\', repeat=3):
        for m in range(64):
            R = {RULES[t] for t in range(6) if m >> t & 1}
            g = gen(d, R, 4)
            if len(g) == 1:
                p = s(next(iter(g)))
                rigid.setdefault(p, []).append(len(R))
    print("\norders obtainable as the UNIQUE order of a single lexicon, with max #rules allowed:")
    for p in sorted(rigid): print(p, "max|R| =", max(rigid[p]), "min|R| =", min(rigid[p]))
    out["rigid_max_rules"] = {p: max(v) for p, v in rigid.items()}
    os.makedirs(os.path.join(os.path.dirname(__file__), "out"), exist_ok=True)
    json.dump(out, open(os.path.join(os.path.dirname(__file__), "out", "e2_ccg_fibres.json"), "w"), indent=1)

if __name__ == "__main__":
    main()
