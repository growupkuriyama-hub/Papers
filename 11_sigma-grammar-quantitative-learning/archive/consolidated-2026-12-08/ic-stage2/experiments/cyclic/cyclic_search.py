"""Finite rank-0/1 adversarial search, counts and explicit failure certificates.

No dependencies beyond Python. Tree encodings: lab or (lab, ...children); leaf
labels l0/l1 are encoded as one-tuples. One-hole contexts are rooted ordered
trees with one occurrence of the unique hole symbol @. Complete legal sort-one
environments are pairs (outer context, ground plug).
"""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import product
import json
import random

I=(0,1)
H=('@',)
L0,L1=('l0',),('l1',)

@lru_cache(maxsize=500000)
def app(K,t):
    if K==H:
        return t
    return (K[0],*(app(ch,t) for ch in K[1:]))

@lru_cache(maxsize=500000)
def size(t):
    return 0 if t==H else 1+sum(map(size,t[1:]))

@lru_cache(maxsize=500000)
def cuts(t):
    """All cuts in ground t, each a pair (outer,plug)."""
    out=[(H,t)]
    for i,ch in enumerate(t[1:]):
        for K,s in cuts(ch):
            out.append(((t[0],*t[1:i+1],K,*t[i+2:]),s))
    return tuple(out)

@lru_cache(maxsize=500000)
def ty(t,eps):
    a=t[0]
    if a=='a':
        z=ty(t[1],eps)
        return tuple(x^eps for x in z)
    if a=='@':
        return I
    if a[0] in 'lrf':
        v=int(a[1])
        return (v,v)
    raise ValueError(t)

def ds(T):
    D0,D1=defaultdict(set),defaultdict(set)
    for t in sorted(T):
        for K,s in cuts(t):
            D0[s].add(K)
            for Z,v in cuts(s):
                D1[Z].add((K,v))
    return D0,D1

def diagnose(T,eps):
    D=ds(T)
    for rank,row in enumerate(D):
        reps={}
        for a, envs in row.items():
            for K in sorted(envs):
                sig=(ty(a,eps), K)
                b=reps.setdefault(sig,a)
                if row[b]!=envs:
                    one,two=a,b
                    if not envs-row[b]:
                        one,two=b,a
                    return dict(rank=rank,first=one,second=two,shared=K,
                                distinguishes=min(row[one]-row[two]))
    return None

def metrics(V,T,eps):
    D0,D1=ds(T)
    rep={}
    for D in (D0,D1):
        for t,env in D.items():
            sig=(ty(t,eps),frozenset(env))
            rep[sig]=min(size(t),rep.get(sig,size(t)))
    ret=[]
    for v in sorted({ty(t,eps) for t in V}):
        vals=[t for t in V if ty(t,eps)==v]
        sig=(v,frozenset(D1[vals[0]]))
        assert all(frozenset(D1[t])==sig[1] for t in vals)
        ret.append((v,min(map(size,vals)),rep[sig]))
    return ret

@lru_cache(None)
def apow(i):
    return H if i==0 else ('a',apow(i-1))

def wiring(*xs):
    t=H
    for K in reversed(xs):
        t=app(K,t)
    return t

def frame(kind, v, anchor):
    if kind=='unary':
        return ('r'+str(v),H)
    if kind=='binary':
        return ('f'+str(v),H,anchor)
    if kind=='right':
        return ('f'+str(v),anchor,H)
    raise ValueError(kind)

def seq(seed,wrap,replace,depth):
    V={seed}
    first=[V]
    p,q,r=map(apow,wrap)
    for _ in range(depth):
        V={wiring(p,x,q,y,r) for x in V for y in V} | replace(V)
        first.append(V)
    return first

def upper_score(V,T,eps):
    lengths={v:min(size(t) for t in T if ty(t,eps)==v) for v in {ty(t,eps) for t in T}}
    return dict(context_only_thickness=max(min(map(size,v)) for v in V),root_min=min(map(size,T)),
                fibre_mins=sorted((v,x) for v,x in lengths.items()),
                max_fibre=max(lengths.values()),size=len(T))

def search(frame_modes, max_level=3):
    counter=Counter(); best={}; survivors=[]
    for eps,anchor,k,wrap,left,right,shape,h,g in product(
            (0,1),(L0,L1),(1,2),product(range(3),repeat=3),(0,1),(0,1),(0,1,2,3,4),frame_modes,frame_modes):
        if shape!=4 and (right!=0 or g!=frame_modes[0]):
            continue
        if shape==0 and h!=frame_modes[0]:
            continue
        l=frame(h,left,anchor)
        r=frame(g,right,anchor)
        def replace(X):
            '''short branch: fixed reset, left/right recursive or bracketing.'''
            if shape==0: return {l}
            if shape==1: return {wiring(l,x) for x in X}
            if shape==2: return {wiring(x,l) for x in X}
            if shape==3: return {wiring(l,x,l) for x in X}
            return {wiring(l,x,r) for x in X}
        levels=seq(apow(k),wrap,replace,2)
        tags=(eps,anchor,k,wrap,left,right,shape,h,g)
        for i in range(1,max_level+1):
            if i>2:
                before=levels[-1]
                p,q,r=map(apow,wrap)
                levels.append({wiring(p,x,q,y,r) for x in before for y in before}|replace(before))
            V=levels[i]; T={app(v,anchor) for v in V}
            x=upper_score(levels[:i+1],T,eps)
            c=(i,)
            counter[c+('tested',)]+=1
            if len(x['fibre_mins'])!=2:
                if i>=2: break
                continue
            counter[c+('two-fibres',)]+=1
            fail=diagnose(T,eps)
            if fail is None:
                for v,_ in x['fibre_mins']:
                    assert diagnose({t for t in T if ty(t,eps)==v},eps) is None
                counter[c+('typed-pass',)]+=1
                x['reps']=metrics(V,T,eps)
                score=x['max_fibre']-x['root_min']
                rank=max(rep for _,_,rep in x['reps'])
                case=(score,rank)
                if i not in best or case>best[i][0]:
                    best[i]=(case,tags,x)
                if score>0:
                    counter[c+('typed-pass-gap',)]+=1
                if i==max_level:
                    survivors.append((tags,x))
            else:
                counter[c+('failure-sort-'+str(fail['rank']),)]+=1
                if i>=2: break
    return dict(counts={str(k):v for k,v in sorted(counter.items())}, best=best,survivors=survivors)

def positive_control():
    V=seq(apow(1),(0,0,0),lambda X:{('r0',H)},2)[2]
    T={app(v,L1) for v in V}
    w=diagnose(T,0)
    assert w is not None and w['rank']==0
    return w

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('task',choices=['unary','branch'])
    p.add_argument('--max-level',type=int,default=3)
    args=p.parse_args()
    print('POSITIVE CONTROL',json.dumps(positive_control()),flush=True)
    # Only frame shapes differ; all positive operations other than a are constants.
    print(json.dumps(search(('unary',) if args.task=='unary' else ('binary','right'),args.max_level),sort_keys=True))
