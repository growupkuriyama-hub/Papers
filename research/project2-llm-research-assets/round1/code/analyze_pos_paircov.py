#!/usr/bin/env python3
"""EXPLORATORY: does all-pairs value-pattern coverage (pairwise tuple coverage, order-free) absorb the pooled
06 reach effect?  pairmiss(w) = number of the 6 coordinate pairs whose value pattern in w never occurs in K.
y = A-half lp and full lp (ckpt 300); controls: A-half/full bigram lp, pairmiss."""
import json, os, sys, random, math, itertools
from collections import defaultdict
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from analyze_pos import load, predictors, RAW
from analyze_pos_ahalf import ahalf_bigram_lp
def pairmiss(s, v):
    m=0
    for i,j in itertools.combinations(range(4),2):
        pat=((v>>i)&1,(v>>j)&1)
        if not any(((u>>i)&1,(u>>j)&1)==pat for u in s): m+=1
    return m
out={}
for arch in ('tf','gru','tfw2'):
    for yk,ctrl in (('valid_lp_ahalf','ahalf'),('valid_lp','full')):
        data=[]
        for r in load(arch):
            if r['row'] not in (9,10,12,13): continue
            P=predictors(r['row'],r['perm']); lb=ahalf_bigram_lp(P['s']) if ctrl=='ahalf' else P['lpb']; c=r['ckpt']['300']
            A=np.array([[1.0 if v in P['lam'] else 0.0, lb[v], pairmiss(P['s'],v), c[yk][v]] for v in P['unseen']]); A-=A.mean(0)
            data+=[((r['row'],r['seed']),x) for x in A]
        X=np.array([d[1][:3] for d in data]); y=np.array([d[1][3] for d in data]); sd=X.std(0); sd[0]=1
        def fit(D,cols):
            Xs=np.array([d[1][cols]/sd[cols] for d in D]); ys=np.array([d[1][3] for d in D]); b,*_=np.linalg.lstsq(Xs,ys,rcond=None)
            return b, 1-((ys-Xs@b)**2).sum()/(ys**2).sum()
        by=defaultdict(list)
        for d in data: by[d[0]].append(d)
        cl=sorted(by)
        for cols,name in (([0,1],'reach+bi'),([0,1,2],'reach+bi+pairmiss'),([1,2],'bi+pairmiss')):
            b,r2=fit(data,cols); res=dict(coef=[float(x) for x in b],r2=float(r2))
            if 0 in cols:
                rng=random.Random(5); bs=sorted(fit([d for c in (rng.choice(cl) for _ in cl) for d in by[c]],cols)[0][0] for _ in range(1000)); res['reach_ci95']=[bs[25],bs[974]]
            out[f'{arch}|{ctrl}|{name}']=res
            print(arch,ctrl,name,'coef',[round(x,2) for x in b],'R2 %.3f'%r2,res.get('reach_ci95',''))
json.dump(out,open(os.path.join(RAW,'..','pos_paircov_exploratory.json'),'w'),indent=1)
# how often is reach06 determined by pairmiss on these rows?
from collections import Counter
cnt=Counter()
for row in (9,10,12,13):
    from ofet_audit_v32 import PERMS
    for p in PERMS:
        P=predictors(row,''.join(map(str,p)))
        for v in P['unseen']: cnt[(row, v in P['lam'], pairmiss(P['s'],v)>0)]+=1
print('row, reach06, pairmiss>0 -> count:',dict(sorted(cnt.items())))
