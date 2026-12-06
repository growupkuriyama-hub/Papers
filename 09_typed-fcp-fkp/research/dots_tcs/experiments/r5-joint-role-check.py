"""Compare literal set-of-context rules with the cooperative role formula."""
from itertools import combinations,product
from pathlib import Path
import runpy
lib=runpy.run_path(str(Path(__file__).with_name('r5-semantic-check.py')))
factors, trace, powerset = (lib[n] for n in ('factors','trace','powerset'))

def literal(L,P,D,r,k):
    if not P:
        return frozenset()
    factors_D=set.union(*(factors(w) for w in D))
    C={(w[:i],w[j:]) for w in P for i in range(3) for j in range(i,3)}
    sing=[{w[i0:2-j0] for w in L if w.startswith(u) and w.endswith(v)
           and (i0:=len(u))+(j0:=len(v))<=2} for u,v in C]
    # Merge grammar labels iff their full quotients are equal: all assignment
    # tuples are explored and transitions depend only on these quotients.
    Q={frozenset(set.intersection(*xs)) for q in range(1,k+1)
       for xs in combinations(sing,q)}
    T={q:q&factors_D for q in Q}
    B=[set.union(*(factors(w) for w in P))]
    indices=[(i,j) for i in range(3) for j in range(i,3)]
    for n in range(1,r+1):
        B.append({tuple(w[i:j] for i,j in t)
                  for w in P for t in product(indices,repeat=n+1)
                  if all(t[j][1]<=t[j+1][0] for j in range(n))})
    rules=[]
    G={q:set(q&B[0]) for q in Q}
    for n in range(1,r+1):
        for cs in product(Q,repeat=n):
            for bs in B[n]:
                O={''.join(a+b for a,b in zip(bs,x))+bs[-1]
                   for x in product(*(T[c] for c in cs))}
                rules.extend((q,cs,bs) for q in Q if O<=q)
    while True:
        old=sum(map(len,G.values()))
        for q,cs,bs in rules:
            N={''.join(a+b for a,b in zip(bs,x))+bs[-1]
               for x in product(*(G[c] for c in cs))}
            assert N<=q,(L,P,D,r,k,q,cs,bs,N)
            G[q].update(N)
        if sum(map(len,G.values()))==old:
            break
    return frozenset().union(*(G[q] for q in Q if T[q]<=L))

def role(L,P,k):
    X={w[0] for w in P}
    Y={w[1] for w in P}
    S=X|Y
    side=[{w[1] for w in L if w[0]==a}&S for a in X]
    side.extend({w[0] for w in L if w[1]==b}&S for b in Y)
    Q={frozenset(set.intersection(*qs)) for i in range(1,k+1)
       for qs in combinations(side,i)}
    return frozenset(a+b for a in S for b in S
       if any(b in q and all(a+s in L for s in q) or
              a in q and all(s+b in L for s in q) for q in Q))

def explore(L,r,k):
    st=[(frozenset(),frozenset())]
    done=set(st)
    for P,D in st:
        H=literal(L,P,D,r,k)
        assert D<=H and H==role(L,P,k)
        for w in L:
            E=D|{w}
            V=P if E<=H else E
            if (V,E) not in done:
                done.add((V,E));st.append((V,E))
    return len(done),len(done)*len(L)

L=frozenset(('uv','xv','xp','yv','yq','vz','wz','pz','qz','su','sh','jk'))
P=L-{'uv','xv','yv'}
assert 'uv' not in literal(L,P,P,1,1)
assert 'uv' in literal(L,P,P,1,2)
assert all('uv' not in role(L,P2,2)
           for P2 in (P-{'xp'},P-{'yq'}))
print('width-two cooperative support passes, singleton owners and either carrier alone fail',flush=True)
for r,k in ((1,2),(2,1),(2,2)):
    sizes=[explore(L,r,k) for L in powerset(''.join(w) for w in product('ab',repeat=2))]
    print(f'rank {r}, width {k}: {len(sizes)} targets; {sum(s for s,t in sizes)} states, {sum(t for s,t in sizes)} transitions',flush=True)
