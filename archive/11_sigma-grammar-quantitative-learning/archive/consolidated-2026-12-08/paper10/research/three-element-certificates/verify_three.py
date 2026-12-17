"""Reproduce/check the three-element classification using Python 3 only."""
import argparse
import gzip
import itertools as it
import json
from collections import Counter
from pathlib import Path

B = range(3)
PAIRS = list(it.product(B, repeat=2))
MASKS = range(1, 7)
RANKS = list(it.product(B, repeat=3))
TWO = [(0, 0, 1), (0, 1, 0), (0, 1, 1)]

def tables():
    return enumerate(it.product(B, repeat=9))

def value(f, x, y):
    return f[3*x+y]

def monoid(f):
    unit = (0, 1, 2)
    generators = [tuple(value(f, x, y) for x in B) for y in B]
    generators += [tuple(value(f, x, y) for y in B) for x in B]
    queue, seen = [unit], {unit}
    for t in queue:
        for g in generators:
            v = tuple(g[x] for x in t)
            if v not in seen:
                queue.append(v)
                seen.add(v)
    return queue

def context(f, trans, absolute_only=False):
    # An absolute witness takes precedence. Proper subsets have size two.
    subsets = ((0, 1, 2),) if absolute_only else ((0, 1, 2), (0, 1), (0, 2), (1, 2))
    for S in subsets:
        for a, b in it.product(trans, repeat=2):
            base = tuple(value(f, a[x], b[y]) for x, y in it.product(S, repeat=2))
            for u in trans:
                out = tuple(u[z] for z in base)
                if len(S) == 3:
                    for R in MASKS:
                        if absolute(out, R):
                            return ["absolute", list(S), R, list(a), list(b), list(u)]
                else:
                    p, q = S
                    R = (1 << p) if out == (p,q,q,q) else (1 << q) if out == (p,p,p,q) else 0
                    if R:
                        return ["relative", list(S), R, list(a), list(b), list(u)]
    return None

def absolute(out, R):
    return all(((R >> z) & 1) == ((R >> x) & (R >> y) & 1)
               for (x,y),z in zip(PAIRS, out))

def free_valid(f, rank, strict=False):
    valid = {}
    for x,y in PAIRS:
        p = value(f,x,y)
        options = []
        for J in range(4):
            if not all(value(f,a,b)==p for a in (B if J&1 else (x,))
                                      for b in (B if J&2 else (y,))):
                continue
            ranks = [rank[z] for j,z in enumerate((x,y)) if not J & (1<<j)]
            if all(k<=rank[p] for k in ranks) and (not strict or ranks.count(rank[p])<=1):
                options.append(J)
        if not options:
            return None
        valid[x,y]=options
    return valid

def closure(f, allowed, cap, rank=None, k=None, valid=None):
    # Capped maxima per (base, nonempty-switch image). A constant child is
    # represented by (base, empty switched set, zero holes).
    n = {(p, 1<<a):1 for p,a in allowed if p!=a and (rank is None or rank[p]==k)}
    while True:
        nxt = n.copy()
        states = [(p,A,m) for (p,A),m in n.items()] + [(p,0,0) for p in B]
        for x,A,m in states:
            for y,C,l in states:
                if m+l == 0:
                    continue
                p = value(f,x,y)
                used = int(m>0) + 2*int(l>0)
                if rank is not None and (rank[p]!=k or all(J&used for J in valid[x,y])):
                    continue
                S=0
                for a,b in PAIRS:
                    if (((A >> a) & 1) and (b == y or ((C >> b) & 1))
                        or ((C >> b) & 1) and a == x):
                        S |= 1 << value(f,a,b)
                if S & (1<<p):
                    continue
                if min(cap,m+l)>nxt.get((p,S),0):
                    nxt[p,S]=min(cap,m+l)
        if n==nxt:
            return max(n.values(),default=0)
        n=nxt

def congruence(f, q):
    g = {}
    for x,y in PAIRS:
        xy=(q[x],q[y])
        z=q[value(f,x,y)]
        if xy in g and g[xy]!=z:
            return None
        g[xy]=z
    return g

def central(f, below, above):
    # Ordered corners (top left, top right, bottom left, bottom right).
    # Variable instances from the two blocks; constants are diagonal.
    seen = {(x,x,y,y) for x,y in PAIRS if above[x]==above[y]}
    seen |= {(x,y,x,y) for x,y in PAIRS if above[x]==above[y]}
    queue = list(seen)
    for i,A in enumerate(queue):
        if below[A[0]]==below[A[1]] and below[A[2]]!=below[A[3]]:
            return False
        for j in range(i+1):
            C=queue[j]
            for a,b in ((A,C),(C,A)):
                z=tuple(value(f,x,y) for x,y in zip(a,b))
                if z not in seen:
                    queue.append(z)
                    seen.add(z)
    return True

def solvable(f):
    identity=(0,1,2)
    unit=(0,0,0)
    if central(f,identity,unit):
        return [list(unit)]
    for q in TWO:
        if congruence(f,q) is not None and central(f,identity,q) and central(f,q,unit):
            return [list(q),list(unit)]
    return None

def upper(f):
    D=set(f)
    dd=list(it.product(D,repeat=2))
    if closure(f,dd,3)<=2:
        return ["cancellation"]
    for rank in RANKS:
        if free_valid(f,rank,True) is not None:
            return ["ranking",list(rank)]
    for rank in RANKS:
        valid=free_valid(f,rank)
        if valid is not None and all(closure(f,dd,4,rank,k,valid)<4 for k in set(rank)):
            return ["layered",list(rank)]
    for q in TWO:
        g=congruence(f,q)
        if g is not None and sum(g.values())%2==0:
            pairs=[(x,y) for x,y in PAIRS if x in D and q[x]==q[y]]
            if closure(f,pairs,2)==1:
                return ["congruence",list(q)]
    return None

def verify(f, cert):
    if cert[0] in ("absolute","relative"):
        kind,S,R,a,b,u=cert
        trans=monoid(f)
        assert all(tuple(t) in trans for t in (a,b,u))
        assert R>0 and R!=sum(1<<x for x in S) and all(not (R>>x&1) or x in S for x in B) and R<8
        assert S==[0,1,2] if kind=="absolute" else S in ([0,1],[0,2],[1,2])
        for x,y in it.product(S,repeat=2):
            z=u[value(f,a[x],b[y])]
            assert z in S and (R>>z&1)==(R>>x & R>>y & 1)
        if kind == "relative":
            assert context(f, trans, absolute_only=True) is None
    else:
        tag,chain=cert[-1],cert[-2]
        assert tag=="solvable" and chain and chain[-1]==[0,0,0]
        prev=(0,1,2)
        for nxt in chain:
            assert tuple(nxt) in TWO+[(0,0,0)] and congruence(f,nxt) is not None
            assert all(prev[x]!=prev[y] or nxt[x]==nxt[y] for x,y in PAIRS)
            assert central(f,prev,nxt)
            prev=nxt
        assert upper(f)==cert[:-2]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument("--generate",type=Path)
    g.add_argument("--verify",type=Path)
    args=p.parse_args()
    counts=Counter()
    path = args.generate or args.verify
    mode = "wt" if args.generate else "rt"
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, mode, encoding="utf-8") as fh:
        for i,f in tables():
            if args.generate:
                row=context(f,monoid(f))
                if row is None:
                    poly,sol=upper(f),solvable(f)
                    if poly is None or sol is None:
                        raise RuntimeError(f"Unclassified table {i}: {f}, {poly}, {sol}")
                    row=poly+[sol,"solvable"]
                fh.write(json.dumps([i,row],separators=(",",":"))+"\n")
            else:
                order,row=json.loads(next(fh))
                assert order==i
                verify(f,row)
            counts[row[0]]+=1
        if args.verify:
            assert not fh.read().strip(), "Extra certificate rows"
    print(dict(sorted(counts.items())))
    assert counts==dict(absolute=18582,relative=24,cancellation=837,ranking=12,layered=12,congruence=216), counts
if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Do not run the certificate checker with -O")
    main()
