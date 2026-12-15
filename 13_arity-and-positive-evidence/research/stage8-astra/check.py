"""Finite checks only. Python 3.10+, no dependencies. No manuscripts are modified."""
from itertools import product
from collections import deque

def power(u,k):
    r=tuple(range(len(u)))
    for _ in range(k):
        r=mul(r,u)
    return r

def mul(a,b):
    return tuple(b[i] for i in a)

def reachable(x, edges):
    seen={x}
    q=deque(seen)
    while q:
        v=q.popleft()
        for y in edges(v):
            if y not in seen:
                q.append(y)
                seen.add(y)
    return seen

def two_state(n, letters, masks):
    # Graph test uses only states, directed paths and letter choices.
    Q=range(n)
    states=reachable(0,lambda v: (a[v] for a in letters))
    def step(x):
        return [(a[x[0]],a[x[1]]) for a in letters]
    sq={x:reachable(x,step) for x in product(Q,repeat=2)}
    bad=set()
    for p,q in product(states,Q):
        if p==q or (q,q) not in sq[p,q]:
            continue
        component={x for x in sq[p,q] if (p,q) in sq[x]}
        if any(sum(w in component for w in step(x))>=2 for x in component):
            bad.update(m for m in masks if any((m>>a)&1 and not (m>>b)&1 for a,b in sq[p,q]))
    return bad

def exposure(n,letters,masks):
    # Quasi-independent oracle: definitions via full transformation semigroup
    # and two words of the same length in one fibre (two-track BFS).
    ident=tuple(range(n))
    gen=set(letters)
    S=set().union(*(reachable(a,lambda v:(mul(v,b) for b in gen)) for a in gen))
    E=[x for x in S if mul(x,x)==x]
    def step(v):
        x,y,d=v
        for i,a in enumerate(letters):
            for j,b in enumerate(letters):
                yield mul(x,a),mul(y,b),d or i!=j
    pairs=reachable((ident,ident,False),step)
    bad=set()
    for e in E:
        if (e,e,True) not in pairs:
            continue
        for h in E:
            if e==h or mul(e,h)!=h or mul(h,e)!=h:
                continue
            for p,q in product(S|{ident},repeat=2):
                a,b=q[e[p[0]]],q[h[p[0]]]
                bad.update(m for m in masks if (m>>a)&1 and not (m>>b)&1)
    return bad

def dfa():
    for n in range(1,4):
        count=bad=0
        for letters in product(tuple(product(range(n),repeat=n)),repeat=2):
            masks=range(1<<n)
            a=two_state(n,letters,masks)
            b=exposure(n,letters,masks)
            from pair_graph import classify
            assert a=={m for m in masks if classify(list(zip(*letters)),{q for q in range(n) if m>>q&1})["failure"]}
            assert a==b,(n,letters,a,b)
            count+=len(masks)
            bad+=len(a)
        print('binary DFA, start 0:',n,'states,',count,'cases,',bad,'failures of F, 0 disagreements')

def occ(w,u):
    i=w.find(u)
    while i>=0:
        yield i
        i=w.find(u,i+1)

def code():
    count=rectangles=0
    for x,y,P,Q,xi in [('0','1','','','2'),('ab','a','ba','aa','ab#'),
                        ('aba','ab','ababa','abaab','b#aba')]:
        A,B=x+y,y+x
        k=(len(P+Q+xi)//len(A))+14
        M=A*k+B
        codes={}
        for i,t in zip('a[]()',product((A,B),repeat=3)):
            c=''.join(t)
            codes[i]=c+M+c+(xi if i=='(' else '')+c
        def enc(w):
            return P+''.join(codes[i] for i in w)+Q
        W={'a'}
        for depth in range(4):
            L={enc(w) for w in W}
            for w in W:
                starts=[]
                offset=len(P)
                for i in w:
                    starts.append(offset+3*len(A))
                    offset+=len(codes[i])
                assert list(occ(enc(w),M))==starts
                count+=1
            # It suffices to test the smallest differing factors after stripping
            # maximal common ends. Any less stripped pair has common padding.
            for a,b in product(L,repeat=2):
                if a==b:
                    continue
                l=next(i for i,(u,v) in enumerate(zip(a,b)) if u!=v)
                r=next(i for i,(u,v) in enumerate(zip(a[::-1],b[::-1])) if u!=v)
                u,v=a[l:len(a)-r],b[l:len(b)-r]
                assert u and v
                for w in L:
                    for j in occ(w,u):
                        assert w[:j]+v+w[j+len(u):] in L
                        rectangles+=1
            if depth<3:
                W={'['+u+v+']' for u,v in product(W,repeat=2)}|{'('+u+')' for u in W}
    print('coded words:',count,'directed occurrence replacements:',rectangles)

if __name__=='__main__':
    dfa()
    code()
