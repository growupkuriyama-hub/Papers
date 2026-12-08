from collections import Counter
from itertools import product
from collections import Counter
from itertools import product

def composition(f,g): return tuple(f[x] for x in g)
def semigroup(gens):
    S=set(gens)
    while True:
        T=S|{composition(f,g) for f in S for g in S}
        if T==S: return S
        S=T
def lg(S):
    for e in S:
        if composition(e,e)!=e: continue
        local={composition(e,composition(f,e)) for f in S}
        if any(not any(composition(f,g)==composition(g,f)==e for g in local)
               for f in local): return False
    return True
def ker(f):
    return tuple(f[i]==f[j] for i in range(len(f)) for j in range(i))
def case(S, q):
    if not lg(S): return "nonLG"
    ranks = {len(set(f)) for f in S}
    if q in ranks:
        assert ranks == {q}
        return "permutations"
    if 1 in ranks: return "rank-one ideal"
    assert ranks == {2}
    if len({ker(f) for f in S})==1: return "common kernel (rank two)"
    assert len({frozenset(f) for f in S})==1
    return "common image, distinct kernels (rank two)"



def pair_test(gens, q):
    nodes=list(product(range(q), repeat=2))
    nxt={p:{(g[p[0]],g[p[1]]) for g in gens} for p in nodes}
    rev={p:set() for p in nodes}
    for p in nodes:
        for y in nxt[p]: rev[y].add(p)
    marked=set((i,i) for i in range(q))
    pending=list(marked)
    while pending:
        for p in rev[pending.pop()]-marked:
            marked.add(p);pending.append(p)
    distinct={p for p in marked if p[0]!=p[1]}
    indeg={p:len(rev[p]&distinct) for p in distinct}
    pending=[p for p,d in indeg.items() if d==0]
    count=0
    while pending:
        p=pending.pop();count+=1
        for y in nxt[p]&distinct:
            indeg[y]-=1
            if indeg[y]==0: pending.append(y)
    return count==len(distinct)

for q in (2,3):
    counts=Counter()
    for table in product(range(q),repeat=q*q):
        gens={table[i*q:(i+1)*q] for i in range(q)} | {table[i::q] for i in range(q)}
        result=pair_test(gens,q)
        assert result==lg(semigroup(gens)),(q,table)
        counts[result]+=1
    print("pair-test",q,counts[True],counts[False])
