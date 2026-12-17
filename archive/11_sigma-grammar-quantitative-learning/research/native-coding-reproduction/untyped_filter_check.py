# Is the filtered target L_n \ {t_n} substitutable WITHOUT typing (one-state observer)? (Sections 5 and 6 witnesses)
from itertools import product
from tree_subst import Checker
def V(n):
    S={'u'}
    for _ in range(n): S={'b'+x+y+'B' for x,y in product(S,repeat=2)}|{'c'+x+'C' for x in S}
    return sorted(S)
def W(n):
    S={'u'}
    for _ in range(n): S={'b'+x+y+'b' for x,y in product(S,repeat=2)}|{'c'+x+'c' for x in S}
    return sorted(S)
def comb(p):
    t=('a',)
    for l in reversed(p): t=('f'+l,t,('z',))
    return t
def chain(p):
    t=('a',)
    for l in reversed(p): t=(l,t)
    return t
one2=lambda x,y:0; one1=lambda x:0
for n in (1,2,3):
    ck=Checker({'a':lambda:0,'z':lambda:0,**{'f'+l:one2 for l in 'ubBcC'}},[0])
    print('Sec5 comb n=%d, L_n minus t_n, untyped: violations (sort0,1,2)='%n,[r[2] for r in ck.run([comb(p) for p in V(n) if 'c' in p])])
    ck=Checker({'a':lambda:0,'u':one1,'b':one1,'c':one1},[0])
    print('Sec6 chain n=%d, L_n minus t_n, untyped: violations (sort0,1,2)='%n,[r[2] for r in ck.run([chain(p) for p in W(n) if 'c' in p])])
