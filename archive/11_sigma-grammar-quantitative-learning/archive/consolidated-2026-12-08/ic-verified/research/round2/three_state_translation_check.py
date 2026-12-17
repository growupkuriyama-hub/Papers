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

for q in (2,3):
    # All binary operations, with a nullary for each carrier value.
    tally=Counter()
    rep={}
    for table in product(range(q),repeat=q*q):
        S=semigroup({table[i*q:(i+1)*q] for i in range(q)}|
                    {table[i::q] for i in range(q)})
        k=case(S,q)
        tally[k]+=1
        if k not in rep: rep[k]=table
    print(q,sum(tally.values()))
    for k,v in sorted(tally.items()):
        print(" ",k,v,"first table",''.join(map(str,rep[k])))
