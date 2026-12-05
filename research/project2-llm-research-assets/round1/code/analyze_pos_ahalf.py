#!/usr/bin/env python3
"""EXPLORATORY: H_A regression with y = A-half log-prob only (combination generalization before copying).
Control = bigram lp restricted to the A-half transitions (BOS..a_3)."""
import json, os, sys, random, math
from collections import defaultdict
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from analyze_pos import load, predictors, RAW
from pos_lm import word_ids, bits, V
def ahalf_bigram_lp(s, alpha=0.1):
    cnt={}; ctx={}
    for v in s:
        w=word_ids(bits(v),bits(v))[:5]
        for i in range(1,5): cnt[(w[i-1],w[i])]=cnt.get((w[i-1],w[i]),0)+1; ctx[w[i-1]]=ctx.get(w[i-1],0)+1
    out=[]
    for v in range(16):
        w=word_ids(bits(v),bits(v))[:5]
        out.append(sum(math.log((cnt.get((w[i-1],w[i]),0)+alpha)/(ctx.get(w[i-1],0)+alpha*V)) for i in range(1,5)))
    return out
res={}
for arch in ('tf','gru','tfw2'):
    for rows,tag in (((9,10,12,13),'pooled'),((10,13),'within_shape')):
        data=[]
        for r in load(arch):
            if r['row'] not in rows: continue
            P=predictors(r['row'],r['perm']); lb=ahalf_bigram_lp(P['s']); c=r['ckpt']['300']
            A=np.array([[1.0 if v in P['lam'] else 0.0, lb[v], c['valid_lp_ahalf'][v]] for v in P['unseen']]); A-=A.mean(0)
            data+= [((r['row'],r['seed']),x) for x in A]
        sd=np.std([d[1][1] for d in data])
        def fit(D):
            X=np.array([[d[1][0],d[1][1]/sd] for d in D]); y=np.array([d[1][2] for d in D]); b,*_=np.linalg.lstsq(X,y,rcond=None); return b
        b=fit(data); by=defaultdict(list)
        for d in data: by[d[0]].append(d)
        cl=sorted(by); rng=random.Random(3); bs=sorted(fit([d for c in (rng.choice(cl) for _ in cl) for d in by[c]])[0] for _ in range(2000))
        res[f'{arch}|{tag}']=dict(beta_reach=float(b[0]),ci95=[bs[50],bs[1949]],beta_bi=float(b[1]))
        print(arch,tag,'beta_reach %.2f [%.2f, %.2f]  beta_ahalf_bigram/sd %.2f'%(b[0],bs[50],bs[1949],b[1]))
json.dump(res,open(os.path.join(RAW,'..','pos_ahalf_exploratory.json'),'w'),indent=1)
