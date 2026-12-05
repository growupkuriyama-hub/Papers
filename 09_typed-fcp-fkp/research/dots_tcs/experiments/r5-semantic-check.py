"""Literal Dual_{1,1}; exhaustive exact-length products and 2-position relations."""
from itertools import combinations, product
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

def linear(L):
    return all(sum(a==b for a,b in zip(u,v))<2
               for u,v in combinations(L,2))

def profiles(L,P,D,out):
    X={w[0] for w in P}
    Y={w[1] for w in P}
    S=X|Y
    assert S==alphabet(D) and D<=out
    Q=[{w[1] for w in L if w[0]==a}&S for a in X]
    Q.extend({w[0] for w in L if w[1]==b}&S for b in Y)
    H={a+b for a in S for b in S
       if any(b in q and all(a+s in L for s in q) or
              a in q and all(s+b in L for s in q) for q in Q)}
    assert H==out,(L,P,D,H,out)
    for w in H:
        assert outputs(L,P,D|{w})==out

def test_matching_parts(T):
    from collections import Counter
    parts=[{v for w in T for i,v in enumerate(w) if i==j} for j in range(3)]
    if len({len(p) for p in parts})!=1:
        return False
    freqs=Counter(w[0] for w in T)
    if not freqs:
        return True
    x=min(freqs,key=freqs.get)
    for a,b,c in T:
        if a==x:
            U={w for w in T if w[0]!=a and w[1]!=b and w[2]!=c}
            if all({w[j] for w in U}==parts[j]-{v} for j,v in enumerate((a,b,c))):
                if test_matching_parts(U):
                    return True
    return False

def make_gadget(T):
    R=set()
    for i,(x,y,z) in enumerate(sorted(T)):
        a,A,b,B,c,C=((f,i) for f in 'aAbBcC')
        R |= {(x,b,c),(a,y,C),(A,B,z),(a,B,c),(A,b,C)}
    return R

if __name__=='__main__':
    sizes=[trace(L,relation) for L in powerset(''.join(w) for w in product('ab','cd','ef')) if linear(L)]
    print('2x2x2 linear relations:',len(sizes),'states:',sum(s for s,t in sizes),'transitions:',sum(t for s,t in sizes),flush=True)
    sizes=[trace(L,profiles) for L in powerset(''.join(w) for w in product('ab',repeat=2))]
    print('overlap two-symbol languages:',len(sizes),'states:',sum(s for s,t in sizes),'transitions:',sum(t for s,t in sizes),flush=True)
    L=frozenset(('ab','xb','dc','dy','cb','ca','jk'))
    P=L-{'cb','ca'}
    W=P|{'cb'}
    out=outputs(L,P,P)
    assert P<=out and 'cb' in out and 'ca' not in out
    assert outputs(L,P,W)==out
    assert outputs(L,W,W)==outputs(L,L,L)==L
    print('stale-pool exactness counterexample checked (saturation exact, reachable output inexact).',flush=True)
    count=0
    for T in powerset(product((0,1),(2,3),(4,5))):
        if len(set().union(*(set(w) for w in T)))!=6:
            continue
        G=make_gadget(T)
        assert linear(G)
        assert test_matching_parts(T)==test_matching_parts(G)
        count+=1
    print('3DM gadget checked on balanced 2x2x2 instances:',count,flush=True)
