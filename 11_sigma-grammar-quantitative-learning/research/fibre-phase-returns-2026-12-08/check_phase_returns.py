"""Deterministic finite audits of the pure parse geometries; not proofs."""

from collections import deque
from itertools import product
from math import gcd
from random import Random


def route(rules,source,dst):
    queue=deque([(source,())])
    seen=set()
    while queue:
        p,path=queue.popleft()
        if p==dst:
            return path
        if p in seen:
            continue
        seen.add(p)
        queue.extend((q,path+(i,)) for i,q in enumerate(rules[p]))
    return None


def follow(rules,p,slots):
    for i in slots:
        p=rules[p][i]
    return p


def fixed_morphisms(rng):
    exact=0
    ordered=0
    tall=0
    twolength=0
    for n in [1,2,3,4]:
        if n<4:
            exams=list(product(tuple(product(range(n),repeat=2)),repeat=n))
        else:
            exams=[]
        exams += [tuple(tuple(rng.randrange(n) for _ in range(rng.randint(2,4)))
                         for _ in range(n)) for _ in range(1000)]
        for rules in exams:
            reach=[{q for q in range(n) if route(rules,p,q) is not None}
                   for p in range(n)]
            sink=min(reach[0],key=lambda p: len(reach[p]))
            assert all(reach[q]==reach[sink] for q in reach[sink])
            trail=[]
            p=sink
            while p not in trail:
                trail.append(p)
                p=rules[p][0]
            d1=len(trail)-trail.index(p)
            back=route(rules,rules[p][1],p)
            assert back is not None
            other=(1,)+back
            depth=d1*len(other)
            assert depth<=n*n
            first=(0,)*depth
            second=other*d1
            assert first!=second and follow(rules,p,first)==follow(rules,p,second)==p
            ordered+=1
            if depth>6:
                continue
            word=(p,)
            for _ in range(depth):
                word=tuple(y for x in word for y in rules[x])
            k=word.index(p,1)
            prefix=word[:k]
            assert word[0]==p and prefix[0]==p and word[k]==p
            exact+=1
            h=rng.randint(4,18)
            lengths=[[1]*n]
            for i in range(depth*h):
                lengths.append([sum(lengths[-1][q] for q in rules[x]) for x in range(n)])
            chosen=list(range(h-1,-1,-rng.randint(1,3)))
            rem=deque([(p,h)])
            used=0
            for i in chosen:
                while rem[0]!=(p,i+1):
                    x,j=rem.popleft()
                    assert x==p and j>i+1
                    rem.extendleft((q,j-1) for q in reversed(word))
                rem.popleft()
                rem.extendleft((q,i) for q in reversed(word))
                assert tuple(rem.popleft() for _ in prefix)==tuple((q,i) for q in prefix)
                assert rem[0]==(p,i)
                used+=sum(lengths[depth*i][q] for q in prefix)
            assert used+sum(lengths[depth*j][x] for x,j in rem)==lengths[depth*h][p]
            assert lengths[depth*h][p]>=2**h
            tall+=1
            twolength+=len({len(x) for x in rules})>1
    print(f"fixed phases: {ordered} ordered returns; {exact} explicit macro words; "
          f"{tall} prefix packings ({twolength} nonuniform arities)")


def width_two(rng):
    good=bad=packed=0
    for _ in range(8000):
        h,r=rng.randrange(4,51),rng.randrange(2,5)
        rules=[None]+[tuple(tuple(rng.randrange(2) for _ in range(r)) for _ in range(2))
                      for _ in range(h)]
        p=[0]*(h+1)
        for i in range(h,0,-1):
            p[i-1]=rules[i][p[i]][0]
        goodlevels=[]
        for i in range(2,h+1):
            exp=tuple(t for q in rules[i][p[i]] for t in rules[i-1][q])
            assert exp[0]==p[i-2]
            if p[i-2] in exp[1:]:
                good+=1
                goodlevels.append(i)
            else:
                bad+=1
                assert rules[i][p[i]].count(p[i-1])==1
                assert rules[i-1][1-p[i-1]]==(1-p[i-2],)*r
        chosen=[i for i in reversed(goodlevels) if i%3==0]
        if not chosen:
            continue
        packed+=1
        rem=deque([(p[h],h)])
        def split():
            x,j=rem.popleft()
            rem.extendleft((q,j-1) for q in reversed(rules[j][x]))
        used=0
        for i in chosen:
            while rem[0]!=(p[i],i):
                assert rem[0][1]>i
                split()
            rem.popleft()
            word=tuple(t for q in rules[i][p[i]] for t in rules[i-1][q])
            rem.extendleft((q,i-2) for q in reversed(word))
            k=word.index(p[i-2],1)
            for _ in range(k):
                assert rem.popleft()[1]==i-2
            assert rem[0]==(p[i-2],i-2)
            used+=k*r**(i-2)
        assert used+sum(r**j for _,j in rem)==r**h
    for k in range(2,24):
        labels=[None]+[i%(k+1)==0 for i in range(1,k*k+k)]
        h=len(labels)-1
        for d in range(1,7):
            def count(x,i,steps,target):
                counts=[1,0] if x==0 else [0,1]
                for j in range(i,i-steps,-1):
                    a,b=counts
                    counts=[a+2*b,a] if labels[j] else [a,a+2*b]
                return counts[target]
            for start in [0,1]:
                spine=start
                positions=0
                for i in range(h,d-1,-1):
                    target=spine
                    for j in range(i,i-d,-1):
                        target = 0 if labels[j] else target
                    positions+=count(spine,i,d,target)>1
                    spine=0 if labels[i] else spine
                assert positions<=k+k*d
    print(f"level-varying width two: {good} good levels, {bad} homogeneous bad steps, "
          f"{packed} packed test parses; layered fixed-window obstruction checked")


def wrapped(rng):
    for _ in range(10000):
        r,h=rng.randrange(2,5),rng.randrange(5,31)
        lam,rho=rng.randrange(6),rng.randrange(6)
        c=max(1,lam+rho)
        if lam+rho==0:
            rho=1
        lengths=[1]
        for i in range(h):
            lengths.append(r*lengths[-1]+c)
        s=rng.randrange(h-2)
        n=lengths[s]
        starts=[lam+i*lengths[s+1]+lam+j*n for i,j in product(range(r),repeat=2)]
        assert starts[1]-starts[0]==n
        assert starts[r]-starts[r-1]==n+c
        d=gcd(n,c)
        selected=list(range(s+c,h,c))
        assert all((j-s)*lam%d==0 and (lengths[j]-n)%d==0 for j in selected)
        rem=deque([('p',h)])
        spent=0
        for i in reversed(selected):
            while rem[0]!=('p',i):
                label,x=rem.popleft()
                if label=='a':
                    spent+=x
                    continue
                assert x>i
                rem.extendleft(reversed([('a',lam)]+[('p',x-1)]*r+[('a',rho)]))
            rem.popleft()
            spent+=lengths[i]
        assert spent+sum(n if tag=='a' else lengths[n] for tag,n in rem)==lengths[h]
        assert len(rem)<=(r+2)*h+1
    print("wrapped duplication: 10000 checks of both return distances, gcd, and gap packing")


if __name__=='__main__':
    rng=Random(20261208)
    fixed_morphisms(rng)
    width_two(rng)
    wrapped(rng)
