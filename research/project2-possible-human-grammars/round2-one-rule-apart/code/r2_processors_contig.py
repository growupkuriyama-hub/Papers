#!/usr/bin/env python3
"""R2-B (added after r2_processors.py; exploratory extension, defined before running):
M2d = M2a with the extra condition that the extracted stack segment consists of words that were
ADJACENT IN THE INPUT (an input-contiguous chunk). M2e = M2c with the same condition.
Stack cells carry (label, input index). Same 0-1 BFS as r2_processors.py."""
import itertools, sys, os, json
from collections import deque
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r2_a1_cost import formula_cost
INF = float('inf')
def contig(seg): 
    idx = sorted(x[1] for x in seg); return idx[-1]-idx[0] == len(idx)-1
def moves(s, pi, M):
    i, st, e = s; n = len(pi); out = []
    if i < n: out.append(((i+1, st+((pi[i], i),), e), 0))
    if st and st[-1][0] == e: out.append(((i, st[:-1], e-1), 0))
    L = len(st)
    for a in range(L):
        for b in range(a+1, L+1):
            seg = st[a:b]; labs = tuple(x[0] for x in seg)
            if not contig(seg): continue
            want = tuple(range(e, e-len(seg), -1))
            if b < L and tuple(reversed(labs)) == want: out.append(((i, st[:a]+st[b:], e-len(seg)), 1))
            if M == 'M2e' and labs == want and not (b == L and len(seg) < 2): out.append(((i, st[:a]+st[b:], e-len(seg)), 1))
    return out
def pcost(pi, M):
    s0 = (0, (), len(pi)); dist = {s0: 0}; dq = deque([s0])
    while dq:
        s = dq.popleft(); d = dist[s]
        if s[2] == 0: return d
        for t, c in moves(s, pi, M):
            if d+c < dist.get(t, INF): dist[t] = d+c; (dq.appendleft if c == 0 else dq.append)(t)
    return INF
out = {}
for n in range(1, 8):
    for M in ('M2d', 'M2e'):
        acc = accns = eq = le = ge = sep = 0; fm = None
        for pi in itertools.permutations(range(1, n+1)):
            p = pcost(pi, M); c = formula_cost(pi)
            if p < INF: acc += 1
            if c is None:
                if p < INF: accns += 1
                continue
            sep += 1; eq += p == c; le += p <= c; ge += p >= c
            if p != c and fm is None: fm = (''.join(map(str, pi)), c, p)
        out[f'{M}_n{n}'] = dict(accepted=acc, accepted_nonsep=accns, sep=sep, p_eq_c=eq, p_le_c=le, p_ge_c=ge, first_mismatch=fm)
        print(n, M, out[f'{M}_n{n}'], flush=True)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'r2_processors_contig.json'), 'w'), indent=1)
