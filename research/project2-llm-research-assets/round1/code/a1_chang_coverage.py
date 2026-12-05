#!/usr/bin/env python3
"""Chang et al. (arXiv:2505.20278v3, Def 3.1-3.2) k-coverage transported to positive data
on X_{2,4} (string view, l=8 positions, X=all position tokens).  With positive-only data the
Consistency clause is vacuous (f = membership indicator restricted to training = 1).
Edge x--x' iff exists index set I with x_I, x'_I having >=k distinct I-co-occurrences in K
and x, x' agree off I.  Half-slot index sets give only trivial equivalences (proved in 05 Lemma C1),
so we compute on full strings over all 2^8 index sets directly (no shortcut) and report the cube part."""
import sys, json, itertools
sys.path.insert(0,'.')
from ofet_audit_v32 import PAPER_ROWS, PERMS, transform_sample, laminar_reach, R
N=2*R
def expand(v): return tuple(((v>>j)&1) for j in range(R))*2  # positions A0..A3 B0..B3 carry slot bits
def coverage(sample,k=1):
    K=[expand(v) for v in sample]
    # equivalences: for each index set I (bitmask over 8 positions), pairs (a,a') with >=k co-occurrences
    eq={}
    for I in range(1,(1<<N)-1):
        idx=[p for p in range(N) if (I>>p)&1]; out=[p for p in range(N) if not (I>>p)&1]
        cnt={}
        for u in K:
            for v in K:
                if u==v: continue
                if all(u[p]==v[p] for p in out):
                    a=tuple(u[p] for p in idx); b=tuple(v[p] for p in idx)
                    ctx=tuple(u[p] for p in out)
                    cnt.setdefault((a,b),set()).add(ctx)
        eq[I]={ab for ab,c in cnt.items() if len(c)>=k}
    # BFS over all 2^8 binary strings (all token strings over the 2 values per position)
    start=set(K); seen=set(K); stack=list(K)
    while stack:
        x=stack.pop()
        for I,pairs in eq.items():
            idx=[p for p in range(N) if (I>>p)&1]
            a=tuple(x[p] for p in idx)
            for (aa,bb) in pairs:
                if aa==a:
                    y=list(x)
                    for p,val in zip(idx,bb): y[p]=val
                    y=tuple(y)
                    if y not in seen: seen.add(y); stack.append(y)
    valid=set(); invalid=0
    for x in seen:
        if x[:R]==x[R:]: valid.add(sum(x[j]<<j for j in range(R)))
        else: invalid+=1
    return frozenset(valid), invalid
res=[]; 
for ri,row in enumerate(PAPER_ROWS,1):
    for p in PERMS:
        s=transform_sample(row,p)
        lam=laminar_reach(s); cov,inv=coverage(s,1)
        res.append(dict(row=ri,perm=''.join(map(str,p)),n_lam=len(lam),n_cov=len(cov),invalid_in_cov=inv,
                        lam_sub_cov=lam<=cov, eq=lam==cov, laminar=sorted(lam), coverage=sorted(cov)))
json.dump(res,open('../results/a1_chang_coverage.json','w'),indent=0)
from collections import Counter
for ri in range(1,14):
    c=Counter((r['n_lam'],r['n_cov'],r['invalid_in_cov'],r['lam_sub_cov'],r['eq']) for r in res if r['row']==ri)
    print(ri,dict(c))
