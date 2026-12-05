"""Literal Dual_{1,1}; exhaustive exact-length products and 2-position relations."""
from itertools import product
from collections import deque

def factors(w):
    return {w[i:j] for i in range(len(w)+1) for j in range(i,len(w)+1)}

def alphabet(W):
    return set().union(*(set(w) for w in W))

def outputs(L,P,D):
    if not P:
        return frozenset()
    F = set().union(*(factors(w) for w in D))
    C = {(w[:i],w[j:]) for w in P for i in range(len(w)+1)
         for j in range(i,len(w)+1)}
    B = {(w[i:j],w[h:k]) for w in P for i in range(len(w)+1)
         for j in range(i,len(w)+1) for h in range(j,len(w)+1)
         for k in range(h,len(w)+1)}
    S = set().union(*(factors(w) for w in P))
    Q = {c:{w[len(c[0]):len(w)-len(c[1])] for w in L
             if len(c[0])+len(c[1]) <= len(w)
             and w.startswith(c[0]) and w.endswith(c[1])} for c in C}
    T = {c:Q[c]&F for c in C}
    # For homogeneous targets at width one, every child test is nonempty
    # and any admitted rule preserves the required length of its parent.
    assert all(T.values())
    rules = [(c,d,u,v) for c in C for d in C for u,v in B
             if all(u+x+v in Q[c] for x in T[d])]
    G = {c: Q[c]&S for c in C}
    while True:
        change = False
        for c,d,u,v in rules:
            add={u+x+v for x in G[d]}-G[c]
            if add:
                assert all(len(x)==len(next(iter(Q[c]))) for x in add)
                G[c].update(add)
                change=True
        if not change:
            break
    return frozenset().union(*(G[c] for c in C if T[c] <= L))

def trace(L, check):
    Z=frozenset()
    todo=deque([(Z,Z)])
    memo={(Z,Z):Z}
    transitions=0
    while todo:
        P,D=todo.popleft()
        out=memo[P,D]
        check(L,P,D,out)
        for w in L:
            E=D|{w}
            V=P if E<=out else E
            transitions+=1
            if (V,E) not in memo:
                memo[V,E]=outputs(L,V,E)
                todo.append((V,E))
    return len(memo),transitions

def box(L,P,D,out):
    n=len(next(iter(L)))
    assert alphabet(P)==alphabet(D)
    expected={''.join(w) for w in product(*[{w[i] for w in D} for i in range(n)])}
    assert out==expected,(L,P,D,out,expected)

def relation(L,P,D,out):
    assert alphabet(P)==alphabet(D)
    assert out <= L
    expected={w for w in L if set(w)<=alphabet(D)}
    assert out == expected,(L,P,D,out,expected)

def powerset(W):
    W=list(W)
    return [frozenset(w for i,w in enumerate(W) if (m>>i)&1)
            for m in range(1,1<<len(W))]

if __name__=='__main__':
    L=frozenset(''.join(w) for w in product('ab','cd','ef'))
    print('2x2x2 product reachable states and transitions:', trace(L,box))
    all_words=[''.join(w) for w in product('abc','xy')]
    sizes=[trace(L,relation) for L in powerset(all_words)]
    print('3x2 bipartite relations:',len(sizes),
          'total states:',sum(s for s,t in sizes),'transitions:',sum(t for s,t in sizes))
