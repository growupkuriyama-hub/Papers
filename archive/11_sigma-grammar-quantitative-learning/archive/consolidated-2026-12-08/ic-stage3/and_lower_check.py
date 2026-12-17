"""Independent finite exhaustive cut checks for and_lower.md."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from and_packed_check import check,ops_for
a,b,f=(0,),(1,),2
ops=ops_for(2,[],[0,0,0,1],[1,0])
@lru_cache(None)
def aux(h,r):
    if not h:
        return {(0 if not r else 1,)}
    m=1<<(h-1)
    return {(f,x,y) for s in range(max(0,r-m),min(m,r)+1)
            for x,y in product(aux(h-1,s),aux(h-1,r-s))}
def targets(n):
    h=(n-1).bit_length()+1
    T,=aux(h,0)
    L={(f,T,T)}
    for j in range(n):
        R=aux(h-1,j+1)
        L.update((f,x,y) for x,y in product(R,R))
        L={(f,x,y) for x,y in product(L,L)}
    return L
def value(t):
    return ops[t[0]](*(value(x) for x in t[1:]))
for n in (1,2):
    L=targets(n)
    src={t for t in L if value(t)==1}
    short=L-src
    assert len(src)==1 and short
    for label,data in [('full',L),('output-zero',short),('output-one',src)]:
        fail=check(2,ops,data,lambda v:True)
        assert fail is None,(n,label,fail)
        print(f'AND n={n}, {label}, {len(data)} trees: sorts zero and one PASS',flush=True)
P=(f,a,a)
broken={(f,P,P),(f,a,(f,P,b))}
assert check(2,ops,broken,lambda v:True)=={'sort':1}
print('Positive control: deliberately broken two-tree family rejected in sort one.')
D,=aux(2,0)
C={D}
for m in range(1,5):
    C={(f,x,a) for x in C}|{(f,a,x) for x in C}
    assert check(2,ops,C,lambda v:True) is None
    print(f'Good comb-only control m={m}, {len(C)} trees: sorts zero and one PASS')
