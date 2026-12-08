# Independent finite checks of two compact codes in the stage-3 booklet (lower.tex):
# (1) binary left projection, leaves a=0 and b=1, tags P0,P2 (u,b), reset F(Q4,.), anchor P6;
# (2) dummy-position self-reset: ternary G(x,y,z)=x xor y, leaf a=1, Q0=G(a,a,a), Q_{j+1}=G(Q_j,Q_j,a),
#     tagged phases u:Q1, b:Q3, terminal m:Q5 (both essential orientations), reset c = G(a,a,.), anchor a.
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
    for _ in range(j): t=('F',t,t)
    return t
def run(name,ops,L,keepval,n):
    ck=Checker(ops,[0,1]); vals=[ck.tval[ck.load(t)[3][0]] for t in L]
    full=ck.run(L); filt=ck.run([t for t,v in zip(L,vals) if v==keepval])
    print('%s n=%d |L|=%d removed=%d full=%s filtered=%s'%(name,n,len(L),sum(v!=keepval for v in vals),[r[:3] for r in full],[r[:3] for r in filt]),flush=True)
# (1)
P=[perf(j,'a') for j in range(7)]; Q4=perf(4,'b')
def enc1(w):
    t=P[6]
    for x in reversed(w):
        t={'u':('F',t,P[0]),'b':('F',t,P[2]),'c':('F',Q4,t)}[x]
    return [t]
for n in (1,2):
    run('projection-compact',{'a':lambda:0,'b':lambda:1,'F':lambda x,y:x},[t for w in W(n) for t in enc1(w)],1,n)
# (2)
Q=[('G',('a',),('a',),('a',))]
for j in range(5): Q.append(('G',Q[-1],Q[-1],('a',)))
tag={'u':Q[1],'b':Q[3],'m':Q[5]}
def enc2(w):
    out=[('a',)]
    for x in reversed(w+'m'):
        if x=='c': out=[('G',('a',),('a',),v) for v in out]
        else: out=[s for v in out for s in (('G',v,tag[x],('a',)),('G',tag[x],v,('a',)))]
    return out
run('dummy-self-reset',{'a':lambda:1,'G':lambda x,y,z:x^y},[t for w in W(1) for t in enc2(w)],0,1)
