#!/usr/bin/env python3
"""Independent exhaustive checks; standard library only. [ ] < > a encode terminals."""
from itertools import product, permutations
from functools import lru_cache

@lru_cache(None)
def level(n):
    return frozenset(words(n))

def words(n):
    if n == 0:
        yield 'a'; return
    prev = level(n-1)
    for x in prev:
        yield '<'+x+'>'
    for x,y in product(prev, repeat=2):
        yield '['+x+y+']'

def full(n):
    w='a'
    for _ in range(n): w='['+w+w+']'
    return w

def unary(n): return '<'*n+'a'+'>'*n

def binary_spine(n):
    w='a'
    for j in range(n): w='['+w+unary(j)+']'
    return w

def member(w,n):
    # Independent recursive-descent recognizer; exact level, whole input.
    def parse(pos,h):
        if pos>=len(w): raise ValueError
        ch=w[pos]; pos+=1
        if h==0:
            if ch!='a': raise ValueError
            return pos
        if ch=='<':
            pos=parse(pos,h-1); closing='>'
        elif ch=='[':
            pos=parse(parse(pos,h-1),h-1); closing=']'
        else: raise ValueError
        if pos>=len(w) or w[pos]!=closing: raise ValueError
        return pos+1
    try: return parse(0,n)==len(w)
    except ValueError: return False

def check_capture(n):
    T='[<a><a>]' + ']'*(n-2)
    Tc='[<a>[aa]]' + ']'*(n-2)
    tail=full(2)+']'*(n-2)
    assert full(n).endswith(tail)
    R=full(n)[:-len(tail)]
    exceptions=set(); total=marked=suffix=0
    for w in words(n):
        total+=1
        if w.count('<')<2: continue
        marked+=1
        if not w.endswith(T): continue
        suffix+=1; y=w[:-len(T)]; v=y+Tc
        if not (member(v,n) and v.count('<')>=2): exceptions.add(y)
    assert exceptions=={R}
    assert len(R)==3*2**n-n-10
    print(f'capture n={n}: |L|={total}, >=2={marked}, ending T={suffix}, exceptions={len(exceptions)}, |R|={len(R)}, R={R!r}')

def check_reps(n):
    M=level(n)-{full(n)}
    # All representatives must accept u_i. Enumerate all its occurrences,
    # then compute the exact quotient by literal prefix/suffix removal against M.
    for i in range(n+1):
        target=level(i) if i<n else M
        witness=unary(i)
        candidates=set()
        for w in M:
            p=w.find(witness)
            while p!=-1:
                candidates.add((w[:p],w[p+len(witness):]))
                p=w.find(witness,p+1)
        def quotient(c):
            p,q=c; l,r=len(p),len(q)
            return frozenset(w[l:len(w)-r] for w in M if len(w)>=l+r and w.startswith(p) and w.endswith(q))
        @lru_cache(None)
        def matches(c): return quotient(c)==target
        for angle_first in (True,False):
            d=unary(n) if angle_first else binary_spine(n)
            reps=set(); failures=0; count=0
            for order in permutations('a[]<>'):
                if (order.index('<')<order.index('['))!=angle_first: continue
                rank={a:j for j,a in enumerate(order)}
                def key(c):
                    p,q=c
                    return (len(p),tuple(map(rank.__getitem__,p)),len(q),tuple(map(rank.__getitem__,q)))
                c=next(c for c in sorted(candidates,key=key) if matches(c))
                p,q=c; reps.add(c); count+=1
                if not (len(d)>=len(p)+len(q) and d.startswith(p) and d.endswith(q)): failures+=1
            assert len(reps)==1
            c=next(iter(reps))
            # n=1 outside claim: b_1=[aa] is unmarked. Context membership
            # for root (empty,empty) still holds as a string pair of b_1.
            expected_failure=(n==1 and i==0 and not angle_first)
            assert failures==(count if expected_failure else 0)
            print(f'rep n={n} i={i}, {"< before [" if angle_first else "[ before <"}: {c!r}, |d|={len(d)}, candidates={len(candidates)}, orders={count}, failures={failures}' + (' (n=1 outside claim)' if expected_failure else ''))
            if n>=2: assert d in M

if __name__=='__main__':
    for n in range(2,6): check_capture(n)
    for n in range(1,5): check_reps(n)
    for n in range(5,101): assert 3*2**(n-1)-2>(n+1)**2
    for n in range(20,101): assert ((n+1)**2+1)*4*(6*n-4)<2**(n-2)
    print('inequality checks through n=100: PASS (unbounded proof in review)')
