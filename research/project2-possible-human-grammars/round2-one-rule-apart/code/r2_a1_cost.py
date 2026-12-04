#!/usr/bin/env python3
"""R2-A1: canonical decomposition cost theorem — independent verification.

c(pi) = min number of <Bx nodes over pure first-order CCG derivations of pi (chain NOD 1..n, 1 highest).
Three implementations, none importing Round 1 code:
  (I)  block_dp: interval DP over label intervals that are position blocks (separating trees),
       slash vector read off pi (Lemma A.1): d_k='/' iff pos(k)<pos(k+1).
  (II) formula on the canonical signed decomposition tree D(pi):
       c(pi) = #{ v in D(pi) : v negative (skew), r(v) < n, pos(r(v)) < pos(r(v)+1) }.
  (III) brute force over all binary bracketings of [1,n] (Catalan many), n <= 8 only.
Non-separable pi: (I) returns INF, (II) reports non-separable; checked to agree.
Usage: python3 r2_a1_cost.py NMAX_ALL NMAX_SEP
  NMAX_ALL: all permutations up to this n (default 8);  NMAX_SEP: separable-only generation up to this n (default 10)
"""
import itertools, sys, json, os, collections
from functools import lru_cache
INF = float('inf')

def positions(pi):
    pos = [None]*(len(pi)+2)
    for p, x in enumerate(pi): pos[x] = p
    return pos

def block_dp(pi):
    n = len(pi); pos = positions(pi)
    def d(k): return '/' if pos[k] < pos[k+1] else '\\'
    isblock = [[False]*(n+2) for _ in range(n+2)]
    for i in range(1, n+1):
        lo = hi = pos[i]
        for j in range(i, n+1):
            lo = min(lo, pos[j]); hi = max(hi, pos[j])
            isblock[i][j] = (hi - lo == j - i)
    C = [[INF]*(n+2) for _ in range(n+2)]
    for i in range(1, n+1): C[i][i] = 0
    for length in range(2, n+1):
        for i in range(1, n-length+2):
            j = i+length-1
            if not isblock[i][j]: continue
            best = INF
            for k in range(i, j):
                if isblock[i][k] and isblock[k+1][j]:
                    bx = 1 if (j < n and d(k) == '\\' and d(j) == '/') else 0
                    v = C[i][k] + C[k+1][j] + bx
                    if v < best: best = v
            C[i][j] = best
    return C[1][n]

def decompose(seq):
    """canonical signed decomposition tree of a sequence of distinct labels (positions = list order).
    returns ('leaf', label) or (sign, [children in POSITION order]) or None if not separable."""
    if len(seq) == 1: return ('leaf', seq[0])
    pm = [max(seq[:t]) < min(seq[t:]) for t in range(1, len(seq))]
    mm = [min(seq[:t]) > max(seq[t:]) for t in range(1, len(seq))]
    if any(pm): sign, cuts = '+', pm
    elif any(mm): sign, cuts = '-', mm
    else: return None
    parts, start = [], 0
    for t, c in enumerate(cuts, start=1):
        if c: parts.append(seq[start:t]); start = t
    parts.append(seq[start:])
    kids = [decompose(p) for p in parts]
    if any(k is None for k in kids): return None
    return (sign, kids)

def labels(node):
    if node[0] == 'leaf': return [node[1]]
    out = []
    for k in node[1]: out += labels(k)
    return out

def formula_cost(pi):
    n = len(pi); pos = positions(pi)
    D = decompose(list(pi))
    if D is None: return None
    tot = 0
    stack = [D]
    while stack:
        v = stack.pop()
        if v[0] == 'leaf': continue
        if v[0] == '-':
            r = max(labels(v))
            if r < n and pos[r] < pos[r+1]: tot += 1
        stack.extend(v[1])
    return tot

def brute(pi):
    """minimum over all binary bracketings T of [1,n] such that pi(T,d) = pi with d forced."""
    n = len(pi); pos = positions(pi)
    d = {k: ('/' if pos[k] < pos[k+1] else '\\') for k in range(1, n)}
    @lru_cache(None)
    def trees(i, j):
        # returns dict: word string -> min cost, over all bracketings of [i,j] with slashes d
        if i == j: return {(i,): 0}
        out = {}
        for k in range(i, j):
            bx = 1 if (j < n and d[k] == '\\' and d[j] == '/') else 0
            for L, a in trees(i, k).items():
                for R, b in trees(k+1, j).items():
                    w = L+R if d[k] == '/' else R+L
                    v = a+b+bx
                    if w not in out or v < out[w]: out[w] = v
        return out
    return trees(1, n).get(tuple(pi), INF)

def gen_sep(n):
    """all separable permutations of length n (as tuples), via direct/skew sums."""
    S = {1: {(1,)}}
    for m in range(2, n+1):
        cur = set()
        for a in range(1, m):
            for x in S[a]:
                for y in S[m-a]:
                    cur.add(x + tuple(v+a for v in y))          # x (+) y
                    cur.add(tuple(v+(m-a) for v in x) + y)      # x (-) y
        S[m] = cur
    return S

def main(NALL=8, NSEP=10):
    out = {'all_perms': {}, 'separable_only': {}}
    for n in range(1, NALL+1):
        mism = 0; nonsep_ok = 0; dist = collections.Counter(); bmis = 0
        for pi in itertools.permutations(range(1, n+1)):
            a = block_dp(pi); b = formula_cost(pi)
            if b is None:
                if a == INF: nonsep_ok += 1
                else: mism += 1
                continue
            if a != b: mism += 1
            dist[b] += 1
            if n <= 7 and brute(pi) != b: bmis += 1
        out['all_perms'][n] = dict(dist=dict(sorted(dist.items())), mismatches_I_vs_II=mism,
                                   nonseparable_INF_and_None=nonsep_ok, mismatches_III_vs_II=(bmis if n <= 7 else 'not run'))
        print('ALL n=%d' % n, out['all_perms'][n], flush=True)
    S = gen_sep(NSEP)
    for n in range(1, NSEP+1):
        mism = 0; dist = collections.Counter()
        for pi in S[n]:
            a = block_dp(pi); b = formula_cost(pi)
            if a != b: mism += 1
            dist[b] += 1
        out['separable_only'][n] = dict(count=len(S[n]), dist=dict(sorted(dist.items())), mismatches_I_vs_II=mism)
        print('SEP n=%d' % n, out['separable_only'][n], flush=True)
    print('c(2314) =', block_dp((2,3,1,4)), formula_cost((2,3,1,4)))
    os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out'), exist_ok=True)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'r2_a1_cost.json'), 'w'), indent=1)

if __name__ == '__main__':
    a = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    b = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    main(a, b)
