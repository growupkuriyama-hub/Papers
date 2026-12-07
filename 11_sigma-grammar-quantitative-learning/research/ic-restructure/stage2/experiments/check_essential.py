"""Both sorts, both fibres, for explicit cases of essential projection."""
import sys
from pathlib import Path
from itertools import product
from collections import defaultdict
from functools import lru_cache
p=Path(__file__).resolve()
sys.path.insert(0,str(p.parents[3]/'native-coding-reproduction'))
from tree_subst import Checker

@lru_cache(None)
def W(i):
    if not i:return ((0,),)
    w=W(i-1)
    return tuple((1,)+u+v+(1,) for u,v in product(w,repeat=2)) + tuple((2,)+u+(2,) for u in w)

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

def run(r,neg,fresh):
    ops={'F':lambda *t:t[0]^neg,'a':lambda:0,'b':lambda:1,'G':lambda x:1-x}
    def perf(h,t):
        for _ in range(h):t=('F',)+(t,)*r
        return t
    a=('a',)
    if neg:
        tags=([perf(0,a),perf(2,a)],[perf(4,a),perf(6,a)],[perf(8,a)])
        anchor=perf(10,a)
    else:
        t=('G',a) if fresh else ('b',)
        tags=([a],[perf(2,a)],[perf(4-int(fresh),t)])
        anchor=perf(6,a)
    def apply(w):
        phases=[(t,range(1,r) if k==2 else (0,)) for k in w for t in tags[k]]
        for ds in product(*(directions for _,directions in phases)):
            t=anchor
            for (sib,_),j in zip(reversed(phases),reversed(ds)):
                children=[sib]*r;children[j]=t;t=('F',*children)
            yield t
    for n in (1,2):
        E=[t for w in W(n) for t in apply(w)]
        M=[t for w in W(n) if 2 in w for t in apply(w)]
        for L in (E,M):
            assert packed(L,ops)
            if n==1 and (neg,fresh)==(False,False):
                assert not any(item[2] for item in Checker(ops,(0,1)).run(L)[:2])
        print('arity, neg, fresh, n, full, filter:',r,neg,fresh,n,len(E),len(M),flush=True)

if __name__=='__main__':
    k={"a":lambda:0,"b":lambda:1,"F":lambda x,y,z:x^y}
    assert not packed([("a",),("F",("b",),("b",),("a",))],k)
    print("shared-padding positive control detects violation",flush=True)
    run(3,False,False)
    run(3,False,True)
    run(2,True,False)
