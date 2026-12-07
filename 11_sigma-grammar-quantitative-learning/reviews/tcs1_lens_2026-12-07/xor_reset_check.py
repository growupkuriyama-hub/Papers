# Independent check of stage-2 proofs/xor_reset.md (XOR + unary constant-zero reset, leaf value 1, anchor D=a)
import sys
from itertools import product
from tree_subst import Checker
sys.setrecursionlimit(100000)
def W(n):
    S={'u'}
    for _ in range(n): S={'b'+x+y+'b' for x,y in product(S,repeat=2)}|{'c'+x+'c' for x in S}
    return sorted(S)
ops={'a':lambda:1,'R':lambda x:0,'F':lambda x,y:x^y}
Q=[('R',('a',))]
for j in range(4): Q.append(('F',Q[-1],Q[-1]))
tag={'u':Q[1],'b':Q[3],'m':Q[4]}
def enc(w):
    out=[('a',)]
    for ph in reversed(w+'m'):
        if ph=='c': out=[('R',v) for v in out]
        else: out=[t for v in out for t in (('F',v,tag[ph]),('F',tag[ph],v))]
    return out
for n in (1,):
    ck=Checker(ops,[0,1]); L=[t for w in W(n) for t in enc(w)]
    vals=[ck.tval[ck.load(t)[3][0]] for t in L]
    full=ck.run(L); filt=ck.run([t for t,v in zip(L,vals) if v==0])
    print('xor+reset n=%d |L|=%d value1(fibre removed)=%d full=%s filtered=%s'%(n,len(L),vals.count(1),[r[:3] for r in full],[r[:3] for r in filt]),flush=True)
