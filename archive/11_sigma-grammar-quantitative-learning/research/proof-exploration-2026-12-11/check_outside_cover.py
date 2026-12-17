from itertools import product
from functools import reduce
from math import lcm
from random import Random

def closure(T, gs):
    names = {}
    pending = [(g,str(i)) for i,g in enumerate(gs)]
    while pending:
        p,w = pending.pop(0)
        if p in names:
            continue
        names[p]=w
        pending.extend((T[p][g],w+str(i)) for i,g in enumerate(gs))
    return names

def ideal(T):
    n = len(T)
    return min(({p}|set(T[p])|{T[i][p] for i in range(n)}|
                {T[T[i][p]][j] for i in range(n) for j in range(n)}
               for p in range(n)),key=len)

def primitive(w):
    return next(w[:j] for j in range(1,len(w)+1) if w[:j]*(len(w)//j)==w)

def pure_fibre(T,gs,w,e):
    r = primitive(w)
    def step(j,c):
        return (j+1)%len(r) if j >= 0 and r[j] == str(c) else -1
    frontier=[(g,step(0,i)) for i,g in enumerate(gs)]
    seen=set()
    while frontier:
        p,j=frontier.pop()
        if (p,j) in seen:
            continue
        seen.add((p,j))
        if p==e and j!=0:
            return False
        frontier.extend((T[p][g],step(j,i)) for i,g in enumerate(gs))
    return True

def has_idem_factor(T,values):
    suffix=set()
    for g in values:
        suffix = {g}|{T[p][g] for p in suffix}
        if any(T[p][p]==p for p in suffix):
            return True
    return False

def triangle(T, values, C):
    """Greedy proof choices; returns three cuts of equal interval type."""
    n=len(T)
    def segment(i,j):
        return reduce(lambda x,y:T[x][y],values[i:j])
    pool=list(range(C))
    selected={}
    for _ in range(n+1):
        i, *later=pool
        buckets=[[] for _ in range(n)]
        x=values[i]
        p=i+1
        for j in later:
            while p<j:
                x=T[x][values[p]]
                p+=1
            buckets[x].append(j)
        e=max(range(n),key=lambda k:len(buckets[k]))
        pool=buckets[e]
        if e in selected:
            h,k=selected[e],pool[0]
            assert segment(h,i)==segment(i,k)==segment(h,k)==e and T[e][e]==e
            return
        selected[e]=i
    raise AssertionError

def instances():
    for n in range(1,4):
        for vals in product(range(n),repeat=n*n):
            T=[vals[i:i+n] for i in range(0,n*n,n)]
            if all(T[T[x][y]][z]==T[x][T[y][z]] for x,y,z in product(range(n),repeat=3)):
                yield T

def run():
    rng=Random(11)
    covers=ties=typings=greedy_intervals=0
    for T in instances():
        m=len(T)
        C=(m+1)**(m+1)
        K=ideal(T)
        es=[p for p in range(m) if p not in K and T[p][p]==p]
        for _ in range(3):
            triangle(T,[rng.randrange(m) for _ in range(C)],C)
            ties+=1
        for gs in product(range(m),repeat=2):
            names=closure(T,gs)
            if len(names)!=m or any(not pure_fibre(T,gs,names[e],e) for e in es):
                continue
            typings+=1
            Delta=lcm(*(len(names[e]) for e in es))
            B_e={}
            for e in es:
                a=names[e]*(Delta//len(names[e]))
                assert reduce(lambda p,c: T[p][gs[int(c)]],a[1:],gs[int(a[0])])==e
                B_e[a]=e
            alphabet=list(product('01',repeat=Delta))
            by=''.join
            def val(a):
                return reduce(lambda p,c:T[p][gs[int(c)]],a[1:],gs[int(a[0])])
            for i in range(60):
                n=rng.choice([4,8,16,32])
                w=[by(rng.choice(alphabet)) for _ in range(n)]
                if B_e and i%3==0:
                    w=[rng.choice(list(B_e)) for _ in range(n)]
                pv=list(map(val,w))
                if reduce(lambda p,q:T[p][q],pv) in K:
                    continue
                covers+=1
                prefs=[None]
                for g in pv:
                    prefs.append(g if prefs[-1] is None else T[prefs[-1]][g])
                assert all(p is None or p not in K for p in prefs)
                last={p:i for i,p in enumerate(prefs)}
                i=0
                pieces=[]
                while i < n:
                    j=last[prefs[i]]
                    if i < j:
                        x=w[i:j]
                        assert x[0] in B_e and all(a==x[0] for a in x)
                        greedy_intervals+=1
                        pieces.append(x)
                    if j<n:
                        pieces.append([w[j]])
                    i=j+1
                assert sum(pieces,[])==w and len(pieces)<=2*m+1
                eligible=0
                for a in B_e:
                    nr=sum(x==a and (j==0 or w[j-1]!=a) for j,x in enumerate(w))
                    eligible+=nr
                    assert nr<=2*(m+1)-1
                for x in range(n):
                    if w[x] in B_e:
                        continue
                    y=x+1
                    while y<n and w[y] not in B_e:
                        y+=1
                    assert y-x < C and not has_idem_factor(T,pv[x:y])
                assert eligible<=len(es)*(2*(m+1)-1)
    print(f'associative endpoint tests: {ties}; onto typings satisfying (F): {typings}; outside words checked: {covers}; pure greedy intervals: {greedy_intervals}')
    # Negative control: two different neutral names violate (F) in U1.
    T=[(0,1),(1,1)]; gs=(0,0,1)
    assert not pure_fibre(T,gs,'0',0)
    w='01'*(2*(len(T)+1))
    assert sum(x=='0' for x in w)>=2*(len(T)+1) and all(gs[int(x)]==0 for x in w)
    print('negative control detected: U1 with two neutral names')
if __name__=='__main__':
    run()
