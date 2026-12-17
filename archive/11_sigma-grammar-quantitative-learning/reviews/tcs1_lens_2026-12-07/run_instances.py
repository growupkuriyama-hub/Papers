import sys, time
from itertools import product
from tree_subst import Checker
sys.setrecursionlimit(100000)
def V(n):
    S={'u'}
    for _ in range(n): S={'b'+x+y+'B' for x,y in product(S,repeat=2)}|{'c'+x+'C' for x in S}
    return S
def W(n):
    S={'u'}
    for _ in range(n): S={'b'+x+y+'b' for x,y in product(S,repeat=2)}|{'c'+x+'c' for x in S}
    return S
def report(name,ck,L,filt,sort2=False):
    t=time.time()
    full=ck.run(L,sort2); f=ck.run(filt,sort2)
    print(name,'|L|=',len(L),'full(sort0,1,2)=',[r[:3] for r in full],'filtered=',[r[:3] for r in f],'%.1fs'%(time.time()-t),flush=True)
    for r in full+f:
        if r[2]: print('   VIOLATION example:',str(r[3])[:600])
# ---- Section 5 combs
def comb(p):
    t=('a',)
    for l in reversed(p): t=('f'+l,t,('z',))
    return t
proj=lambda x,y:x; zero=lambda x,y:0
ops5={'a':lambda:1,'z':lambda:0,'fu':proj,'fb':proj,'fB':proj,'fc':zero,'fC':zero}
which=sys.argv[1:] or ['comb','neg','imp','nand']
if 'comb' in which:
  for n in (1,2,3):
    ck=Checker(ops5,[0,1]); L=[comb(p) for p in V(n)]
    tn=[t for t,p in zip(L,V(n)) if 'c' not in p]; assert len(tn)==1
    report('Sec5 comb n=%d'%n,ck,L,[t for t in L if t not in tn],sort2=(n<=2))
# ---- Section 8 codes
def perfect(j,leaf='a'):
    t=(leaf,)
    for _ in range(j): t=('f',t,t)
    return t
if 'neg' in which:
  opsN={'a':lambda:0,'f':lambda x,y:1-x}
  P=[perfect(j) for j in range(11)]
  def encN(w):
    t=P[10]
    for a in reversed(w):
        if a=='u': t=('f',('f',t,P[2]),P[0])
        elif a=='b': t=('f',('f',t,P[6]),P[4])
        else: t=('f',P[8],t)
    return t
  for n in (1,2):
    ck=Checker(opsN,[0,1]); L=[encN(w) for w in W(n)]
    rare=[t for t in L if ck.tval[ck.intern(('f',()))] is None] if False else None
    vals=[]; 
    for t in L:
        lab,ch,par,sid=ck.load(t); vals.append(ck.tval[sid[0]])
    print(' neg n=%d root values'%n, sorted(vals))
    report('Sec8 negproj n=%d'%n,ck,L,[t for t,v in zip(L,vals) if v==1])
if 'imp' in which:
  opsI={'a':lambda:0,'f':lambda x,y:(1-x)|y}
  P=[perfect(j) for j in range(11)]
  D=('f',P[8],('a',))
  def encI(w):
    t=D
    for a in reversed(w):
        if a=='u': t=('f',P[5],('f',P[3],t))
        elif a=='b': t=('f',P[6],('f',P[2],t))
        else: t=('f',t,P[4])
    return t
  for n in (1,2):
    ck=Checker(opsI,[0,1]); L=[encI(w) for w in W(n)]
    vals=[ck.tval[ck.load(t)[3][0]] for t in L]
    print(' imp n=%d root values'%n, sorted(vals))
    report('Sec8 implication n=%d'%n,ck,L,[t for t,v in zip(L,vals) if v==1])
if 'nand' in which:
  for leaf in (0,1):
    opsD={'a':(lambda:0) if leaf==0 else (lambda:1),'f':lambda x,y:1-(x&y)}
    H=9 if leaf==0 else 8; js=(0,2,4,6,1) if leaf==0 else (1,5,3,7,0)
    P=[perfect(j) for j in range(H+2)]
    code={'u':[js[0],js[1]],'b':[js[2],js[3]],'c':[js[4]]}
    def encD(w):
        out=[P[H+1]]
        for a in reversed(w):
            for j in reversed(code[a]):
                tags=[('f',P[H],P[j]),('f',P[j],P[H])]
                out=[(('f',T,v) if a in 'ub' else ('f',v,T)) for v in out for T in tags]
        return out
    for n in (1,):
        ck=Checker(opsD,[0,1]); L=[t for w in W(n) for t in encD(w)]
        vals=[ck.tval[ck.load(t)[3][0]] for t in L]
        print(' nand leaf=%d n=%d |L|=%d value counts'%(leaf,n,len(L)),{v:vals.count(v) for v in (0,1)},flush=True)
        report('Sec8 NAND leaf=%d n=%d (full, no cut bound)'%(leaf,n),ck,L,[t for t,v in zip(L,vals) if v==1])
