#!/usr/bin/env python3
"""Interval-restricted Chang coverage Cover^{(f)}: index sets I restricted to unions of <= f
maximal intervals of the 8 physical positions.  Compare with 06 laminar reach."""
import sys, json
sys.path.insert(0,'.')
from ofet_audit_v32 import PAPER_ROWS, PERMS, transform_sample, laminar_reach, R, run_intervals
N=2*R
def expand(v): return tuple(((v>>j)&1) for j in range(R))*2
def coverage(sample,f=None,k=1):
    K=[expand(v) for v in sample]
    eq={}
    for I in range(1,(1<<N)-1):
        if f is not None and len(run_intervals(I))>f: continue
        idx=[p for p in range(N) if (I>>p)&1]; out=[p for p in range(N) if not (I>>p)&1]
        cnt={}
        for u in K:
            for v in K:
                if u!=v and all(u[p]==v[p] for p in out):
                    cnt.setdefault((tuple(u[p] for p in idx),tuple(v[p] for p in idx)),set()).add(tuple(u[p] for p in out))
        eq[I]=[ab for ab,c in cnt.items() if len(c)>=k]
    seen=set(K); stack=list(K)
    while stack:
        x=stack.pop()
        for I,pairs in eq.items():
            idx=[p for p in range(N) if (I>>p)&1]; a=tuple(x[p] for p in idx)
            for aa,bb in pairs:
                if aa==a:
                    y=list(x)
                    for p,val in zip(idx,bb): y[p]=val
                    y=tuple(y)
                    if y not in seen: seen.add(y); stack.append(y)
    return frozenset(sum(x[j]<<j for j in range(R)) for x in seen if x[:R]==x[R:]), sum(1 for x in seen if x[:R]!=x[R:])
res=[]
for ri,row in enumerate(PAPER_ROWS,1):
    for p in PERMS:
        s=transform_sample(row,p); lam=laminar_reach(s)
        d=dict(row=ri,perm=''.join(map(str,p)),n_lam=len(lam))
        for f in (1,2,3,4):
            c,inv=coverage(s,f); d[f'n_cov{f}']=len(c); d[f'eq{f}']=(c==lam); d[f'sub{f}']=(c<=lam); d[f'sup{f}']=(lam<=c)
        res.append(d)
json.dump(res,open('../results/a2_interval_coverage.json','w'),indent=0)
from collections import Counter
for ri in range(1,14):
    print(ri,dict(Counter((r['n_lam'],r['n_cov1'],r['n_cov2'],r['n_cov3'],r['n_cov4'],r['eq2'],r['sub2']) for r in res if r['row']==ri)))
print('eq2 all:',sum(r['eq2'] for r in res),'/',len(res),' cov2 subset of lam:',sum(r['sub2'] for r in res))
