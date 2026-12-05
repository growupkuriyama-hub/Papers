#!/usr/bin/env python3
"""FUNC-overlap protocol: y = x1*x2*x3 in a finite group G (default S_4).
Chang k-coverage transported exactly (Def 3.1-3.2) with index sets restricted to the proper
nonempty subsets of {1,2,3}.  Consistency is checked (all co-occurrences must have equal outputs).
Classes of test items:
  L  : laminar-covered = reachable from a training anchor using substitutions on ONE index set only
       (chains of equivalences on that same index set allowed)  [Def A.4 with 3 slots]
  P  : Chang-covered but not L (requires alternating index sets: path-only)
  U  : not Chang-covered."""
import itertools, random, json, sys
def sym_group(n):
    els=list(itertools.permutations(range(n))); idx={p:i for i,p in enumerate(els)}
    mul=[[idx[tuple(a[b[i]] for i in range(n))] for b in els] for a in els]  # (a*b)(i)=a(b(i))
    return els,mul
def split(G_mul, frac, seed, k=1, I_sets=((0,1),(1,2))):
    n=len(G_mul); rng=random.Random(seed)
    allx=list(itertools.product(range(n),repeat=3)); rng.shuffle(allx)
    ntr=int(frac*len(allx)); train=set(allx[:ntr])
    f=lambda x: G_mul[G_mul[x[0]][x[1]]][x[2]]
    # equivalence components per I: union-find over fragments, edge if >=k co-occurrence contexts and consistent
    comps={}
    for I in I_sets:
        out=[p for p in range(3) if p not in I]
        byctx={}
        for x in train: byctx.setdefault(tuple(x[p] for p in out),[]).append(x)
        pairctx={}; bad=set()
        for ctx,xs in byctx.items():
            for u in xs:
                for v in xs:
                    if u<v:
                        a=tuple(u[p] for p in I); b=tuple(v[p] for p in I)
                        key=(min(a,b),max(a,b))
                        if f(u)!=f(v): bad.add(key)
                        pairctx.setdefault(key,set()).add(ctx)
        parent={}
        def find(a):
            parent.setdefault(a,a)
            while parent[a]!=a: parent[a]=parent[parent[a]]; a=parent[a]
            return a
        for key,cs in pairctx.items():
            if key in bad or len(cs)<k: continue
            ra,rb=find(key[0]),find(key[1])
            if ra!=rb: parent[ra]=rb
        groups={}
        for a in list(parent): groups.setdefault(find(a),set()).add(a)
        comps[I]={a:frozenset(g) for g in groups.values() for a in g}
    def nbrs(x,I):
        a=tuple(x[p] for p in I)
        if a not in comps[I]: return []
        res=[]
        for b in comps[I][a]:
            y=list(x)
            for p,val in zip(I,b): y[p]=val
            res.append(tuple(y))
        return res
    # laminar: one index set, closure under that I only (components are already transitive)
    L=set()
    for I in I_sets:
        for x in train: L.update(nbrs(x,I))
    L|=train
    # Chang path coverage
    C=set(train); st=list(train)
    while st:
        x=st.pop()
        for I in I_sets:
            for y in nbrs(x,I):
                if y not in C: C.add(y); st.append(y)
    test=[x for x in allx if x not in train]
    cls={x:('L' if x in L else 'P' if x in C else 'U') for x in test}
    # sanity: coverage must be correct (consistency) -- every covered item has a covered-path anchor with same output
    return train, test, cls, f
def alt_group(n):
    els=[p for p in itertools.permutations(range(n)) if sum(1 for i in range(n) for j in range(i+1,n) if p[i]>p[j])%2==0]
    idx={p:i for i,p in enumerate(els)}
    mul=[[idx[tuple(a[b[i]] for i in range(n))] for b in els] for a in els]
    return els,mul
ALL_I=((0,),(1,),(2,),(0,1),(1,2),(0,2))
if __name__=='__main__':
    from collections import Counter
    for name,(els,mul),fracs in (('S4',sym_group(4),(0.04,0.05,0.07,0.1)),('A5',alt_group(5),(0.01,0.015,0.02))):
        for frac in fracs:
            tr,te,cl,f=split(mul,frac,0,1); tr2,te2,cl2,_=split(mul,frac,0,1,ALL_I)
            print(name,frac,'train',len(tr),'restricted',dict(Counter(cl.values())),'allI',dict(Counter(cl2.values())))
    raise SystemExit
    els,mul=sym_group(4)
    for frac in (0.05,0.1,0.15,0.2,0.3):
        for k in (1,2):
            tr,te,cl,f=split(mul,frac,0,k)
            from collections import Counter
            print(frac,'k',k,'train',len(tr),Counter(cl.values()))
