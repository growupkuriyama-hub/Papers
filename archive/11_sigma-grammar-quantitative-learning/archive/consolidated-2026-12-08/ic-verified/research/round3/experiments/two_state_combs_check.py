from collections import defaultdict
from itertools import product

# Grammar words, using distinct opening and closing tokens.
def family(n):
    L = {"u"}
    for _ in range(n):
        L = {"b"+x+y+"B" for x,y in product(L, repeat=2)} | {"c"+x+"C" for x in L}
    return sorted(L)

A = (0,1)
def f(l,x,y):
    return 0 if l in 'cC' else x

def value(t):
    if t == "a": return 1
    if t == "d": return 0
    l,x,y=t
    return f(l,value(x),value(y))

def comb(w,t="a"):
    for l in reversed(w): t=(l,t,"d")
    return t

def replace(t,addr,s):
    if not addr: return s
    l,x,y=t
    return (l,replace(x,addr[1:],s),y) if addr[0]==0 else (l,x,replace(y,addr[1:],s))

def nodes(t,addr=()):
    yield addr,t
    if isinstance(t,tuple):
        _,x,y=t
        yield from nodes(x,addr+(0,))
        yield from nodes(y,addr+(1,))

def evaluate_context(t,a):
    if t == "x": return a
    if not isinstance(t,tuple): return value(t)
    l,x,y=t
    return f(l,evaluate_context(x,a),evaluate_context(y,a))

def assert_substitutable(distributions, key):
    seen={}
    for u, cs in distributions.items():
        for c in cs:
            k=(key(u),c)
            if k in seen: assert seen[k]==cs, (u,k)
            else: seen[k]=cs

for n in range(1,4):
    L=family(n)
    word_dist=defaultdict(set)
    for w in L:
        for i in range(len(w)+1):
            for j in range(i,len(w)+1):
                word_dist[w[i:j]].add((w[:i],w[j:]))
    assert_substitutable(word_dist,lambda _: None)
    for words in (L,[w for w in L if "c" in w]):
        D0,D1=defaultdict(set),defaultdict(set)
        for w in words:
            tree=comb(w)
            for adr,t in nodes(tree):
                K=replace(tree,adr,"x")
                D0[t].add(K)
                for adr2,v in nodes(t):
                    Z=replace(t,adr2,"x")
                    D1[Z].add((K,v))
        if words == L:
            assert_substitutable(D0,lambda _:None)
            assert_substitutable(D1,lambda _:None)
        assert_substitutable(D0,value)
        assert_substitutable(D1,lambda Z:tuple(evaluate_context(Z,a) for a in A))
    pure=[w for w in L if value(comb(w))==1]
    assert len(pure)==1 and len(pure[0])==3*2**n-2
    print(n,len(L),len(word_dist),2*len(pure[0])+1)

