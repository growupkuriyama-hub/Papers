from itertools import permutations, combinations, product
for m in (2,3):
    n=3; indices=tuple(product(range(m),range(n)))
    hs=0
    for order in permutations(indices):
        pos={ti:j for j,ti in enumerate(order)}
        if any(len({pos[(t,i)]<pos[(u,i)] for i in range(n)})>1
               for t,u in combinations(range(m),2)): continue
        if any(len({pos[(t,i)]<pos[(u,j)] for i,j in combinations(range(n),2)})>1
               for t,u in product(range(m),repeat=2)): continue
        hs+=1
        rel={t:{u for u in range(m)
                if not (max(pos[t,i] for i in range(n))<min(pos[u,i] for i in range(n)) or
                        max(pos[u,i] for i in range(n))<min(pos[t,i] for i in range(n)))}
             for t in range(m)}
        for tt in rel.values():
            assert all(rel[t]==tt for t in tt)
            region=[(t,i) for t,i in order if t in tt]
            assert pos[region[-1]]-pos[region[0]]+1==len(region)
            run=[tuple(ii for _,ii in region[j:j+len(tt)]) for j in range(0,len(region),len(tt))]
            assert run in [[(i,)*len(tt) for i in range(n)],[(i,)*len(tt) for i in reversed(range(n))]]
    print(m,n,hs)
