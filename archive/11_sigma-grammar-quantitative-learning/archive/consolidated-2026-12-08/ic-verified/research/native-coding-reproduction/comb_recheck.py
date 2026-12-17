import sys,time
from itertools import product
from tree_subst import Checker
def V(n):
    S={'u'}
    for _ in range(n): S={'b'+x+y+'B' for x,y in product(S,repeat=2)}|{'c'+x+'C' for x in S}
    return sorted(S)
def comb(p):
    t=('a',)
    for l in reversed(p): t=('f'+l,t,('z',))
    return t
proj=lambda x,y:x; zero=lambda x,y:0
ops5={'a':lambda:1,'z':lambda:0,'fu':proj,'fb':proj,'fB':proj,'fc':zero,'fC':zero}
for n in (1,2,3):
    ck=Checker(ops5,[0,1]); words=V(n); L=[comb(p) for p in words]
    vals=[ck.tval[ck.load(t)[3][0]] for t in L]
    assert sum(vals)==1 and vals[[('c' not in p) for p in words].index(True)]==1
    filt=[t for t,v in zip(L,vals) if v==0]
    r1=ck.run(L,True); r2=ck.run(filt,True)
    print('comb n=%d |L|=%d full'%(n,len(L)),[x[:3] for x in r1],'filtered',[x[:3] for x in r2],flush=True)
