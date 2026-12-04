#!/usr/bin/env python3
"""E1: width hierarchy of chain linearizations.

pi is a word order: tuple of command labels 1..n read left to right.
blocks(S) = number of maximal runs of consecutive positions occupied by the labels in S.
wfix(pi)  = max_k blocks({k..n})            (fixed chain hierarchy 1->2->...->n)
wfree(pi) = min over binary bracketings of [1,n] of max blocks over the bracketing's intervals.
Usage: python3 e1_width.py NMAX
"""
import itertools, sys, json, os
from functools import lru_cache

def positions(pi):
    n = len(pi); pos = [0]*(n+1)
    for p, x in enumerate(pi): pos[x] = p
    return pos

def interval_blocks(pi):
    """B[i][j] = blocks of {i..j} (1-indexed command labels)."""
    n = len(pi); pos = positions(pi)
    B = [[0]*(n+2) for _ in range(n+2)]
    for i in range(1, n+1):
        occ = [False]*(n+2)
        b = 0
        for j in range(i, n+1):
            p = pos[j]+1  # 1-indexed positions, occ has sentinels 0 and n+1
            b += 1 - occ[p-1] - occ[p+1]
            occ[p] = True
            B[i][j] = b
    return B

def wfree(pi, B=None):
    n = len(pi)
    if B is None: B = interval_blocks(pi)
    W = [[0]*(n+2) for _ in range(n+2)]
    for i in range(1, n+1): W[i][i] = 1
    for length in range(2, n+1):
        for i in range(1, n-length+2):
            j = i+length-1
            best = min(max(W[i][k], W[k+1][j]) for k in range(i, j))
            W[i][j] = max(B[i][j], best)
    return W[1][n]

def wfix(pi, B=None):
    n = len(pi)
    if B is None: B = interval_blocks(pi)
    return max(B[k][n] for k in range(1, n+1))

def delete_value(pi, v):
    return tuple(x if x < v else x-1 for x in pi if x != v)

def contains(pi, pat):
    k = len(pat)
    for idx in itertools.combinations(range(len(pi)), k):
        sub = [pi[i] for i in idx]
        order = sorted(sub)
        if tuple(order.index(x)+1 for x in sub) == pat:
            return True
    return False

def is_simple(pi):
    n = len(pi)
    if n <= 2: return True
    for i in range(n):
        lo = hi = pi[i]
        for j in range(i+1, n):
            lo = min(lo, pi[j]); hi = max(hi, pi[j])
            if j-i+1 < n and hi-lo == j-i:
                return False
    return True

def main(NMAX):
    out = {"counts": {}, "basis": {}, "closure_ok": {}, "simple_in_w2": {}, "examples": {}}
    classes = {}  # name -> {n: set}
    for n in range(1, NMAX+1):
        cnt = {}
        sets = {"wfree<=1": set(), "wfree<=2": set(), "wfix<=1": set(), "wfix<=2": set()}
        dist_free = {}; dist_fix = {}
        sep_check_fail = 0
        for pi in itertools.permutations(range(1, n+1)):
            B = interval_blocks(pi)
            a = wfree(pi, B); b = wfix(pi, B)
            dist_free[a] = dist_free.get(a, 0)+1; dist_fix[b] = dist_fix.get(b, 0)+1
            if a <= 1: sets["wfree<=1"].add(pi)
            if a <= 2: sets["wfree<=2"].add(pi)
            if b <= 1: sets["wfix<=1"].add(pi)
            if b <= 2: sets["wfix<=2"].add(pi)
            if n <= 8:
                sepp = not (contains(pi, (2,4,1,3)) or contains(pi, (3,1,4,2)))
                if sepp != (a == 1): sep_check_fail += 1
            assert b >= a, (pi, a, b)  # fixed tree is one of the bracketings
        out["counts"][n] = {"wfree_dist": dist_free, "wfix_dist": dist_fix,
                            **{k: len(v) for k, v in sets.items()},
                            "sep_check_failures(n<=8)": sep_check_fail}
        for k, v in sets.items():
            classes.setdefault(k, {})[n] = v
        print(n, out["counts"][n], flush=True)
    # closure and basis
    for name, byn in classes.items():
        ok = True; basis = []
        for n in range(2, NMAX+1):
            prev = byn[n-1]
            for pi in itertools.permutations(range(1, n+1)):
                dels = [delete_value(pi, v) for v in range(1, n+1)]
                if pi in byn[n]:
                    if not all(d in prev for d in dels): ok = False
                else:
                    if all(d in prev for d in dels): basis.append(pi)
        out["closure_ok"][name] = ok
        out["basis"][name] = ["".join(map(str, p)) if len(p) < 10 else str(p) for p in basis]
        print(name, "closed:", ok, "basis(len<=%d):" % NMAX, len(basis), out["basis"][name][:40], flush=True)
    for n in range(1, NMAX+1):
        out["simple_in_w2"][n] = sum(1 for p in classes["wfree<=2"][n] if is_simple(p) and n >= 4)
    print("simple perms with wfree<=2:", out["simple_in_w2"])
    os.makedirs(os.path.join(os.path.dirname(__file__), "out"), exist_ok=True)
    with open(os.path.join(os.path.dirname(__file__), "out", "e1_width_n%d.json" % NMAX), "w") as f:
        json.dump(out, f, indent=1, default=str)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
