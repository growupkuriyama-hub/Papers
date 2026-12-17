# Independent check of Lemma 5.1 (word factors): two-sided substitutability of V_n and W_n, empty factor included.
import sys
from collections import defaultdict
from itertools import product
def V(n):
    S={'u'}
    for _ in range(n): S={'b'+x+y+'B' for x,y in product(S,repeat=2)}|{'c'+x+'C' for x in S}
    return S
def W(n):
    S={'u'}
    for _ in range(n): S={'b'+x+y+'b' for x,y in product(S,repeat=2)}|{'c'+x+'c' for x in S}
    return S
def check(L):
    D=defaultdict(set)
    for w in L:
        m=len(w)
        for i in range(m+1):
            for j in range(i,m+1):
                D[w[i:j]].add((w[:i],w[j:]))
    byctx=defaultdict(list)
    for y,cs in D.items():
        for c in cs: byctx[c].append(y)
    bad=0
    for c,ys in byctx.items():
        d0=D[ys[0]]
        for y in ys[1:]:
            if D[y]!=d0: bad+=1
    return len(D),sum(map(len,D.values())),bad
for n in range(0,5):
    for name,f in (('V',V),('W',W)):
        L=f(n); print(name,n,'words',len(L),'maxlen',max(map(len,L)),'factors/incid/violations',check(L),flush=True)
