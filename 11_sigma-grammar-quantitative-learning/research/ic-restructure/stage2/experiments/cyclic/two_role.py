"""Third bounded attack: two mutually alternating rank-one grammar profiles."""
import argparse
import json
import random
import sys
from collections import Counter
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cyclic_search import *

def settings(rnd, force_identity=False):
    eps=0 if force_identity else rnd.randrange(2)
    base=[apow(rnd.choice((1,2,3))) for _ in range(2)]
    # With role tags, even resets having equal outputs stay syntactically distinct.
    tagged=rnd.randrange(2)
    pars=[]
    for i in (0,1):
        pads=tuple(rnd.randint(0,4) for _ in range(3))
        vals=(1,rnd.randrange(2)) if eps==0 else (rnd.randrange(2),rnd.randrange(2))
        l=('r'+str(vals[0])+('open'+str(i) if tagged else ''),H)
        r=('r'+str(vals[1])+('close'+str(i) if tagged else ''),H)
        pars.append((pads,l,r,rnd.randrange(2)))
    return eps,base,pars,tagged

def gen(base,pars,depth):
    X,Y=base
    V=[{X},{Y}]
    for level in range(depth):
        new=[]
        for i in (0,1):
            pad,l,r,wrapper=pars[i]
            p,q,s=map(apow,pad)
            short={wiring(l,z,r) for z in V[i]} if wrapper else {wiring(l,r)}
            new.append({wiring(p,x,q,y,s) for x in V[i] for y in V[1-i]}|short)
        V=new
        yield level+1,V

def main():
    arg=argparse.ArgumentParser()
    arg.add_argument('--trials',type=int,default=512)
    arg.add_argument('--seed',type=int,default=81256)
    arg.add_argument('--max-level',type=int,default=3)
    a=arg.parse_args()
    rnd=random.Random(a.seed); ct=Counter(); best={}
    for j in range(a.trials):
        eps,base,pars,tagged=settings(rnd,force_identity=j%2==0)
        costs=[1]+list(map(size,base))
        for n,V in gen(base,pars,a.max_level):
            ct[n,'tested']+=1
            costs+=list(min(map(size,v)) for v in V)
            T={app(t,L0) for t in V[0]}
            x=upper_score(V,T,eps)
            x['context_only_thickness']=max(costs)
            if len(x['fibre_mins'])!=2:
                if n>=2: break
                continue
            ct[n,'both-fibres']+=1
            w=diagnose(T,eps)
            if w:
                ct[n,'failure-sort-'+str(w['rank'])]+=1
                if n>=2: break
                continue
            # Validate both output fibres, not only the original language.
            for v,_ in x['fibre_mins']:
                assert diagnose({t for t in T if ty(t,eps)==v},eps) is None
            x['reps']=metrics(V[0],T,eps)
            ct[n,'typed-pass']+=1
            score=x['max_fibre']-x['root_min']
            if n not in best or score>best[n][0]:
                best[n]=(score,j,(eps,base,pars,tagged),x)
    print(json.dumps(dict(seed=a.seed,trials=a.trials,counts={str(k):v for k,v in sorted(ct.items())},best=best),sort_keys=True))
if __name__=='__main__':
    main()
