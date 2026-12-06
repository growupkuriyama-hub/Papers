"""Exhaustive typed substitutability on generated fixed-signature witnesses."""
from collections import defaultdict
from functools import lru_cache
from itertools import product

# IDs 0 and 1 are the unique leaf and a parameter. All other IDs are binary.
nodes = [None, None]
ids = {}
def f(x, y):
    t = x, y
    if t not in ids:
        ids[t] = len(nodes)
        nodes.append(t)
    return ids[t]

@lru_cache(None)
def factors(t):
    """Return (subtree, outer one-hole context) pairs."""
    p = {(t, 1)}
    if t > 1:
        l, r = nodes[t]
        p.update((u, f(K, r)) for u, K in factors(l))
        p.update((u, f(l, K)) for u, K in factors(r))
    return tuple(p)

@lru_cache(None)
def value(t, x):
    if t == 0: return 0
    if t == 1: return x
    return 1 - value(nodes[t][0], x)

def words(n):
    W = {'u'}
    for i in range(n):
        W = {'b'+v+w+'b' for v,w in product(W,repeat=2)} | {'c'+v+'c' for v in W}
    return W

P=[0]
for i in range(10):
    P.append(f(P[-1],P[-1]))
def encode(v):
    t=P[10]
    for a in reversed(v):
        if a=='u': t=f(f(t,P[2]),P[0])
        elif a=='b': t=f(f(t,P[6]),P[4])
        else: t=f(P[8],t)
    return t

@lru_cache(None)
def size(t):
    if t<2: return int(t==0)
    l,r=nodes[t]
    return 1+size(l)+size(r)

def verify(n):
    L={encode(w) for w in words(n)}
    rare=[t for t in L if value(t,0)==0]
    assert len(rare)==1
    D0=defaultdict(set);D1=defaultdict(set)
    for t in L:
        for s,K in factors(t):
            D0[s].add(K)
            for v,Z in factors(s):
                D1[Z].add((K,v))
    for i,D in enumerate((D0,D1)):
        seen={}
        for u,cs in D.items():
            for c in cs:
                k=((value(u,0),value(u,1)),c)
                o=seen.setdefault(k,u)
                assert D[o]==cs, (n,i,u,o,k)
    print(f'n={n} trees={len(L)} sort0={len(D0)} sort1={len(D1)} rare_nodes={size(rare[0])}')

if __name__=='__main__':
    for n in range(1,3): verify(n)
    print('PASS')
