"""Exhaustive finite checks of ternary literal AND minors using an atom layer."""
from functools import lru_cache
from itertools import product
from collections import defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'native-coding-reproduction'))
from tree_subst import Checker

def packed(L,ops):
    vals=[]; trees=[]; all_t={}
    maps=[(0,1)]; frames={}; prefixes={}
    ds=(defaultdict(set),defaultdict(set))
    def term(t):
        k=(t[0],tuple(term(c) for c in t[1:]))
        if k not in all_t:
            all_t[k]=len(vals)
            vals.append(ops[k[0]](*(vals[i] for i in k[1])))
            trees.append(k)
        return all_t[k]
    def go(i,outer,chain):
        ds[0][i].add(outer)
        z=0
        ds[1][z].add((outer,i))
        for label,pos,siblings,k in reversed(chain):
            key=(label,pos,siblings,z)
            if key not in frames:
                frames[key]=len(maps)
                v=tuple(vals[s] for s in siblings)
                maps.append(tuple(ops[label](*(v[:pos]+(t,)+v[pos:])) for t in maps[z]))
            z=frames[key]
            ds[1][z].add((k,i))
        label,ids=trees[i]
        for pos,c in enumerate(ids):
            siblings=ids[:pos]+ids[pos+1:]
            k=prefixes.setdefault((outer,label,pos,siblings),len(prefixes)+1)
            go(c,k,chain+[(label,pos,siblings,outer)])
    for t in L:
        go(term(t),0,[])
    for D,types in zip(ds,(vals,maps)):
        incid={}
        cls={}
        for obj,ctxs in D.items():
            key=frozenset(ctxs)
            index=cls.setdefault(key,len(cls))
            for ctx in ctxs:
                if incid.setdefault((types[obj],ctx),index)!=index:
                    return False
    return True

a,b=('a',),('b',)
def case(n,pad,fun):
    def F(l,r):return ('F',pad,l,r)
    @lru_cache(None)
    def aux(h,k):
        if h==0:return {F(a,a) if k==0 else F(b,b)}
        m=1<<(h-1)
        return {F(l,r) for i in range(max(0,k-m),min(m,k)+1)
                for l,r in product(aux(h-1,i),aux(h-1,k-i))}
    h=(n-1).bit_length()+1
    T,=aux(h,0)
    L={F(T,T)}
    for j in range(n):
        R=aux(h-1,j+1)
        L.update(F(l,r) for l,r in product(R,R))
        L={F(l,r) for l,r in product(L,L)}
    ops={'a':lambda:1,'b':lambda:0,'F':fun}
    @lru_cache(None)
    def val(t):return ops[t[0]](*(val(c) for c in t[1:]))
    good={t for t in L if val(t)==1}
    bad=L-good
    assert len(good)==1 and bad
    for label,data in [('full',L),('bad',bad),('good',good)]:
        assert packed(data,ops),(n,pad,label)
        if n==1:
            assert not any(row[2] for row in Checker(ops,(0,1)).run(data)[:2])
        print(f'n={n} pad={pad[0]} {label} ({len(data)} trees) sorts 0,1 PASS',flush=True)

for n in (1,2):
    case(n,a,lambda z,x,y:z&x&y)
    case(n,b,lambda z,x,y:z|(x&y))

# Removing the separate-atom interface is not a valid general transfer:
# XOR ignores its third argument here but a side cut creates a new use of a.
ops={'a':lambda:0,'b':lambda:1,'F':lambda z,x,y:x^y}
assert Checker(ops,(0,1)).run([a,('F',a,b,b)])[0][2]>0
assert not packed([a,('F',a,b,b)],ops)
print('Positive control: repeated literal padding without the interface rejected.')
