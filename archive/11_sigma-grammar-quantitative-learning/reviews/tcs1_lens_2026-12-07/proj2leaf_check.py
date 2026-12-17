# Independent check of Cor 7.10 (binary left projection, leaves of both values), sorts 0 and 1, n=1,2.
import sys
from itertools import product
from tree_subst import Checker
sys.setrecursionlimit(100000)
def W(n):
    S={'u'}
    for _ in range(n): S={'b'+x+y+'b' for x,y in product(S,repeat=2)}|{'c'+x+'c' for x in S}
    return sorted(S)
def perf(j,leaf):
    t=(leaf,)
    for _ in range(j): t=('f',t,t)
    return t
P=[perf(j,'a0') for j in range(11)]; Q8=perf(8,'a1')
ops={'a0':lambda:0,'a1':lambda:1,'f':lambda x,y:x}
def enc(w):
    t=P[10]
    for a in reversed(w):
        if a=='u': t=('f',('f',t,P[2]),P[0])
        elif a=='b': t=('f',('f',t,P[6]),P[4])
        else: t=('f',Q8,t)
    return t
for n in (1,2):
    ck=Checker(ops,[0,1]); L=[enc(w) for w in W(n)]
    vals=[ck.tval[ck.load(t)[3][0]] for t in L]
    full=ck.run(L); filt=ck.run([t for t,v in zip(L,vals) if v==1])
    print('proj two leaves n=%d |L|=%d values=%s full=%s filtered=%s'%(n,len(L),sorted(vals),[r[:3] for r in full],[r[:3] for r in filt]),flush=True)
