"""Recheck incidence of shared ground/context operands on small witnesses."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from sys import argv

def words(n):
    W={'u'}
    for _ in range(n):
        W={'b'+v+w+'b' for v,w in product(W,repeat=2)}|{'c'+v+'c' for v in W}
    return W

def check(kind,n,depth=None,leaf=0):
    nodes=[None,None]; ids={}
    def f(l,r):
        key=l,r
        if key not in ids:
            ids[key]=len(nodes); nodes.append(key)
        return ids[key]
    @lru_cache(None)
    def parts(t,d=None):
        p={(t,1)}
        if t>1 and d!=0:
            l,r=nodes[t]; d=None if d is None else d-1
            p.update((u,f(K,r)) for u,K in parts(l,d))
            p.update((u,f(l,K)) for u,K in parts(r,d))
        return tuple(p)
    @lru_cache(None)
    def val(t,x):
        if t==0:return leaf
        if t==1:return x
        a,b=nodes[t];p,q=val(a,x),val(b,x)
        if kind=='imp':return (1-p)|q
        return 1-(p&q)
    @lru_cache(None)
    def size(t):
        return 1+sum(map(size,nodes[t])) if t>1 else int(t==0)
    P=[0]
    for _ in range(10):P.append(f(P[-1],P[-1]))
    if kind=='imp':
        A=f(P[8],0); C={'u':[(1,P[5]),(1,P[3])],'b':[(1,P[6]),(1,P[2])],'c':[(0,P[4])]}
    else:
        H=9 if leaf==0 else 8; A=P[H+1]
        j0,j1,j2,j3,j4=(0,2,4,6,1) if leaf==0 else (1,5,3,7,0)
        C={'u':[(1,P[j0]),(1,P[j1])],'b':[(1,P[j2]),(1,P[j3])],'c':[(0,P[j4])]}
    def place(w):
        S={A}
        for c in reversed(w):
            for side,t in reversed(C[c]):
                tags={t} if kind=='imp' else {f(P[H],t),f(t,P[H])}
                S={f(v,T) if side==0 else f(T,v) for v,T in product(S,tags)}
        return S
    L=set().union(*(place(w) for w in words(n)))
    rare={t for t in L if val(t,0)==0}
    w='u'
    for _ in range(n):w='b'+w+w+'b'
    assert rare==place(w)
    for label,W in [('full',L),('filtered',L-rare)]:
        D0=defaultdict(set); D1=defaultdict(set)
        for t in W:
            for s,K in parts(t,depth):
                D0[s].add(K)
                for v,Z in parts(s,depth):
                    D1[Z].add((K,v))
        for i,D in enumerate((D0,D1)):
            seen={}
            for u,cs in D.items():
                for c in cs:
                    k=((val(u,0),val(u,1)),c)
                    o=seen.setdefault(k,u)
                    assert D[o]==cs,(kind,n,label,i,o,u,c)
        print(kind,n,label,'leaf',leaf,'trees',len(W),'operands',len(D0),len(D1),
              'incidences',sum(map(len,D1.values())),'cut_bound',depth,flush=True)
    print(kind,n,'leaf',leaf,'rare',len(rare),'smallest-rare',min(map(size,rare)),flush=True)

if __name__=='__main__':
    for n in [1,2]:check('imp',n)
    check('nand',1,3)
    check('nand',1,3,leaf=1)
    print('PASS')
