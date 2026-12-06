from itertools import product
from collections import defaultdict
for n in range(1,5):
    width=n.bit_length()
    base={"u"}
    for i in range(1,n+1):
        code=format(i,f'0{width}b')
        base={'b'+u+v+'B' for u,v in product(base,repeat=2)}|{'c'+code+'C'}
    dist=defaultdict(set)
    for w in base:
        for i in range(len(w)+1):
            for j in range(i,len(w)+1):
                dist[w[i:j]].add((w[:i],w[j:]))
    owner={}
    for w,d in dist.items():
        for p in d:
            if p in owner: assert d==dist[owner[p]],(w,owner[p],p)
            else: owner[p]=w
    print(n,len(base),len(dist))
