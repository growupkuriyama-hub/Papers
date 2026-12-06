"""Regression: explicit buffered histories versus direct projected role graph."""
from itertools import combinations, product
from collections import deque
from random import Random

def role(w):
    a,b=w
    return frozenset({(0,a),(1,b)})

def graph(L,k):
    E={w:role(w) for w in L}
    row={(i,a):frozenset(w[1-i] for w in L if w[i]==a) for r in E.values() for i,a in r}
    def h(R):
        J={x for i,x in R}
        A=[row[r]&J for r in sorted(R)]
        Q=set.intersection
        ints=[frozenset.intersection(*v) for t in range(1,min(k,len(A))+1)
              for v in combinations(A,t)]
        return frozenset((a,b) for a,b in L if {a,b}<=J and
                         any((b in q and q<=row[(0,a)]) or (a in q and q<=row[(1,b)]) for q in ints))
    def roles(P):
        return frozenset().union(*(E[w] for w in P))
    # Direct trace state space: read one new datum at a time.
    base=(frozenset(),frozenset())
    direct={base}; todo=deque([base]); outputs=set()
    while todo:
        D,P=todo.popleft(); H=h(roles(P)); outputs.add(H)
        for w in L-D:
            data=D|{w}; state=(data,P if w in H else data)
            if state not in direct: direct.add(state);todo.append(state)
    directly_reached={roles(P) for _,P in direct}
    # Pure role search; no corpus or pool sets stored.
    all_roles=sorted(roles(L))
    masks=[frozenset(S) for t in range(len(all_roles)+1) for S in combinations(all_roles,t)]
    reached={frozenset()}
    for R in masks:
        if R not in reached: continue
        H=h(R)
        for S in masks:
            if not R<S or S in reached: continue
            available=roles([v for v in H if E[v]<=S])
            if any(E[w]<=S and S<=(R|E[w]|available) for w in L-H): reached.add(S)
    assert reached==directly_reached,(L,k)
    assert {h(R) for R in reached}==outputs
    return len(direct),len(reached)

total=[0,0]; count=0
rng=Random(130611)
for n,k in ((2,1),(2,2),(2,3),(3,1),(3,2),(3,3)):
    target=list(product(range(n),repeat=2))
    sparse=[i for i in range(1,1<<len(target)) if i.bit_count()<=6]
    masks=sparse if n==2 else rng.sample(sparse,80)
    for m in masks:
        L=frozenset(w for i,w in enumerate(target) if m>>i&1)
        a,b=graph(L,k)
        total[0]+=a;total[1]+=b;count+=1
print(count,'target/width instances; aggregate direct states:',total[0],
      'reset-role states:',total[1],'; exact equalities all passed')
