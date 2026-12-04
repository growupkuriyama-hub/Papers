#!/usr/bin/env python3
"""Which word orders can a single LIFO stack PRODUCE when the input is a planning order of the chain?
input order 'top-down' = 1,2,...,n ; 'bottom-up' = n,...,1. Output = word order pi. Compare with Av classes."""
import itertools
def producible(inp):
    n=len(inp); res=set()
    def go(i, st, out):
        if len(out)==n: res.add(tuple(out)); return
        if i<n: go(i+1, st+[inp[i]], out)
        if st: go(i, st[:-1], out+[st[-1]])
    go(0, [], []); return res
def cont(p,pat):
    for idx in itertools.combinations(range(len(p)),len(pat)):
        s=[p[i] for i in idx]; o=sorted(s)
        if tuple(o.index(x)+1 for x in s)==pat: return True
    return False
for n in range(1,8):
    td=producible(tuple(range(1,n+1))); bu=producible(tuple(range(n,0,-1)))
    S=list(itertools.permutations(range(1,n+1)))
    cls={q:{p for p in S if not cont(p,q)} for q in [(2,1,3),(3,1,2),(1,3,2),(2,3,1)]}
    print(n,'top-down plan:',len(td),[ ''.join(map(str,q)) for q,c in cls.items() if c==td],
          '| bottom-up plan:',len(bu),[''.join(map(str,q)) for q,c in cls.items() if c==bu])
