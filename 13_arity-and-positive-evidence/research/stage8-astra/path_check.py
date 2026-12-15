"""Exact regular-language equality for each finite test case by a product search."""
from itertools import product
from check import mul, reachable
from pair_graph import classify

def verify(n,letters):
    states=range(n)
    one=tuple(states)
    S=set().union(*(reachable(a,lambda v:(mul(v,b) for b in letters)) for a in letters))
    E={e for e in S if mul(e,e)==e}
    M=S|{one}
    ideals={x:{mul(mul(p,x),q) for p,q in product(M,repeat=2)} for x in S}
    visits=0
    for mask in range(1<<n):
        F={q for q in states if (mask>>q)&1}
        exposed={e for e in E if any(h!=e and mul(e,h)==mul(h,e)==h and
                   any(q[e[p[0]]] in F and q[h[p[0]]] not in F for p,q in product(M,repeat=2))
                   for h in E)}
        paths=classify(list(zip(*letters)),F)['paths']
        def edge(state):
            x,vertices=state
            for k,g in enumerate(letters):
                ends=frozenset(paths[v][k] for v in vertices if k in paths[v])
                y=mul(x,g)
                assert bool(ends)==bool(ideals[y]&exposed),(n,letters,F,x,k)
                yield y,ends
        visits+=len(reachable((one,frozenset(paths)),edge))
    return visits

if __name__=='__main__':
    for n in range(1,4):
        for k in (2,3) if n<=2 else (2,):
            visits=sum(verify(n,letters) for letters in product(tuple(product(range(n),repeat=n)),repeat=k))
            print('states',n,'alphabet',k,'DFAs',(n**(n*k))*(1<<n),'product states visited',visits,'all languages agree')
