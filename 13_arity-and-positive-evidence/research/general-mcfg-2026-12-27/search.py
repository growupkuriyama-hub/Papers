"""Counterexample search for the letter-shift step (2b).
Random MCFGs of fan-out 2 with empty components; languages truncated at length M;
keep those satisfying the one- and two-hole conditions (letter-set typing) on the
truncation. For every realized patterned nonterminal and EVERY raw context that has
the required gaps, move a letter, take every equal-typed completion, and compare
the resulting name with the original effective tuple in all contexts within M."""
import random, itertools, sys, time
seed,T=int(sys.argv[1]),float(sys.argv[2]); R=random.Random(seed); M=8
ty=lambda t: tuple(frozenset(x) for x in t)
def rnd():
    al='abc'[:R.choice([2,3])]; G={'A':[], 'B':[]}
    e=lambda p:R.choice(al) if R.random()<p else ''
    for n in 'AB':
        G[n].append((((e(.75),),(e(.75),)),()))
        if R.random()<.5: G[n].append((((e(.6),),(e(.6),)),()))
        for _ in range(R.choice([1,1,2])):
            if R.random()<.75: G[n].append((((e(.5),(0,0),e(.4)),(e(.4),(0,1),e(.5))),(n,)))
            else:
                m='A' if n=='B' else 'B'; G[n].append((((e(.5),(0,0)),((0,1),e(.5))),(m,)))
    o=R.choice([[(0,0),(1,0),(0,1),(1,1)],[(0,0),(1,0),(1,1),(0,1)],[(0,0),(0,1),(1,0),(1,1)]])
    s=[]
    for v in o: s+= [e(.25),v]
    G['S']=[((tuple(s+[e(.2)]),),('A','B'))]
    return G
def ev(rho,ch): return tuple(''.join(x if isinstance(x,str) else ch[x[0]][x[1]] for x in c) for c in rho)
def yields(G):
    Y={n:set() for n in G}; go=True
    while go:
        go=False
        for n in G:
            for rho,k in G[n]:
                for ch in itertools.product(*[list(Y[x]) for x in k]):
                    if sum(len(c) for y in ch for c in y)>M: continue
                    o=ev(rho,ch)
                    if sum(map(len,o))<=M and o not in Y[n]: Y[n].add(o); go=True
    return Y
def ctxs(G,Y):
    C={n:set() for n in G}; C['S'].add(('','')); q=[('S',('',''))]
    while q:
        n,c=q.pop()
        for rho,k in G[n]:
            for i,b in enumerate(k):
                sib=[list(Y[x]) if j!=i else [None] for j,x in enumerate(k)]
                for ch in itertools.product(*sib):
                    s=c[0]; g=[]
                    for j,comp in enumerate(rho):
                        for x in comp:
                            if isinstance(x,str): s+=x
                            elif x[0]==i: g.append(s); s=''
                            else: s+=ch[x[0]][x[1]]
                        s+=c[j+1]
                    g.append(s); g=tuple(g)
                    if sum(map(len,g))<=M and g not in C[b]: C[b].add(g); q.append((b,g))
    return C
def occ(L):
    P={}
    for w in L:
        n=len(w)
        for i in range(n):
            for j in range(i+1,n+1):
                P.setdefault((w[i:j],),set()).add((w[:i],w[j:]))
                for k in range(j+1,n):
                    for l in range(k+1,n+1): P.setdefault((w[i:j],w[k:l]),set()).add((w[:i],w[j:k],w[l:]))
    return P
ln=lambda t:sum(map(len,t))
def eq(P,x,y):
    a,b=P.get(x,set()),P.get(y,set()); m=M-max(ln(x),ln(y))
    return {c for c in a if ln(c)<=m}=={c for c in b if ln(c)<=m}
def good(P):
    by={}
    for x,cs in P.items():
        for c in cs: by.setdefault((c,ty(x)),[]).append(x)
    done=set()
    for v in by.values():
        for k in itertools.combinations(sorted(v,key=ln),2):
            if k not in done:
                done.add(k)
                if not eq(P,*k): return None
    return by
stat=dict(gram=0,kept=0,X=0,merged=0,shift=0,names=0,bad=0); t0=time.time(); ex=None
while time.time()-t0<T:
    G=rnd(); stat['gram']+=1; Y=yields(G); L={y[0] for y in Y['S'] if y[0]}
    if len(L)<4 or len(L)>250: continue
    P=occ(L); by=good(P)
    if by is None: continue
    stat['kept']+=1; C=ctxs(G,Y)
    for A in 'AB':
        seen=set()
        for c in C[A]:
            for u in Y[A]:
                if ln(c)+ln(u)>M or not any(u): continue
                J=tuple(bool(x) for x in u); mer= all(J) and c[1]==''
                y=(u[0]+u[1],) if mer else tuple(x for x in u if x)
                key=(u,mer)
                if key in seen: continue
                seen.add(key); stat['X']+=1; stat['merged']+=mer
                for E in C[A]:
                    if ln(E)+ln(u)>M: continue
                    if all(J) and not mer and E[1]=='': continue
                    if all(J) and mer and E[1]:
                        stat['shift']+=1; a=u[0][-1]; x0=u[0][:-1]
                        if x0: E1=(E[0],a+E[1],E[2]); u0=(x0,u[1]); J1=lambda z:(z[0]+a+z[1],)
                        else: E1=(E[0]+a+E[1],E[2]); u0=(u[1],); J1=lambda z:(a+z[0],)
                    elif all(J) and mer: E1=(E[0],E[2]); u0=y; J1=lambda z:z
                    elif all(J): E1=E;u0=y;J1=lambda z:z
                    elif J[0]: E1=(E[0],E[1]+E[2]);u0=y;J1=lambda z:z
                    else: E1=(E[0]+E[1],E[2]);u0=y;J1=lambda z:z
                    assert E1 in P[u0]
                    for z in by[(E1,ty(u0))]:
                        n=J1(z); stat['names']+=1
                        if ty(n)!=ty(y) or not eq(P,n,y):
                            stat['bad']+=1; ex=ex or (G,A,c,u,E,z,n,y)
print(seed,stat,ex)
