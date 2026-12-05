#!/usr/bin/env python3
"""Explicit shortest Cover^{(2)} path to a word outside 06 LReach (K10, identity order),
plus bigram-support vs laminar listing for rows 10/13 identity order."""
import sys; sys.path.insert(0,'.')
from ofet_audit_v32 import PAPER_ROWS, transform_sample, laminar_reach, run_intervals, R
from a0_ngram_vs_laminar import ngram_closure
N=2*R
def expand(v): return tuple(((v>>j)&1) for j in range(R))*2
def s4(v): return ''.join(str((v>>(3-i))&1) for i in range(4))  # paper notation x0..x3 = bits 3..0
s=transform_sample(PAPER_ROWS[9],(0,1,2,3)); K=[expand(v) for v in s]; lam=laminar_reach(s)
edges=[]
for I in range(1,(1<<N)-1):
    if len(run_intervals(I))>2: continue
    idx=[p for p in range(N) if (I>>p)&1]; out=[p for p in range(N) if not (I>>p)&1]
    for u in K:
        for v in K:
            if u!=v and all(u[p]==v[p] for p in out):
                edges.append((I,idx,tuple(u[p] for p in idx),tuple(v[p] for p in idx),u,v))
from collections import deque
prev={x:None for x in K}; dq=deque(K)
while dq:
    x=dq.popleft()
    for I,idx,a,b,u,v in edges:
        if tuple(x[p] for p in idx)==a:
            y=list(x)
            for p,val in zip(idx,b): y[p]=val
            y=tuple(y)
            if y not in prev: prev[y]=(x,I,u,v); dq.append(y)
def vec(x): return sum(x[j]<<j for j in range(R))
pos=['A0','A1','A2','A3','B0','B1','B2','B3']
targets=[x for x in prev if x[:R]==x[R:] and vec(x) not in lam]
for t in targets:
    path=[]; y=t
    while prev[y] is not None: path.append((prev[y],y)); y=prev[y][0]
    print('target',s4(vec(t)),'path length',len(path),'from sample word',s4(vec(y)))
    for (xp,I,u,v),yy in reversed(path):
        print('   ',s4(vec(xp)),'->',s4(vec(yy)),' I=',[pos[p] for p in range(N) if (I>>p)&1],' witnessed by',s4(vec(u)),'~',s4(vec(v)))
print('K10 (paper notation):',[s4(v) for v in s])
print('laminar reach missing:',[s4(v) for v in range(16) if v not in lam])
print('bigram support:',sorted(s4(v) for v in ngram_closure(s,2)))
s13=transform_sample(PAPER_ROWS[12],(0,1,2,3))
print('K13:',[s4(v) for v in s13],' lam missing',[s4(v) for v in range(16) if v not in laminar_reach(s13)],' bigram',sorted(s4(v) for v in ngram_closure(s13,2)))
