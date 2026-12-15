# Independent check of Stage 8 Theorem (pair of states) on small DFAs.
import itertools, random, sys
def run(n,k,trials,seed):
    rnd=random.Random(seed); bad=0; pos=0
    for _ in range(trials):
        delta=[[rnd.randrange(n) for a in range(k)] for q in range(n)]
        F={q for q in range(n) if rnd.random()<0.5}
        # transition semigroup (positive words), with shortlex reps (BFS)
        gens=[tuple(delta[q][a] for q in range(n)) for a in range(k)]
        comp=lambda f,g: tuple(g[f[q]] for q in range(n))  # f then g
        reps={}; frontier=[]
        for a,g in enumerate(gens):
            if g not in reps: reps[g]=(a,); frontier.append(g)
        while frontier:
            nf=[]
            for f in frontier:
                for a,g in enumerate(gens):
                    h=comp(f,g)
                    if h not in reps: reps[h]=reps[f]+(a,); nf.append(h)
            frontier=nf
        T=list(reps); idem=[e for e in T if comp(e,e)==e]
        ident=tuple(range(n)); Ts=T+[ident]
        inC=lambda g: g[0] in F  # initial state 0
        # words of each element up to length L (for fibre commutation test)
        L=7; fib={}
        for l in range(1,L+1):
            for w in itertools.product(range(k),repeat=l):
                f=ident
                for a in w: f=comp(f,gens[a])
                fib.setdefault(f,[]).append(w)
        def noncomm(e):
            ws=fib.get(e,[])
            for u in ws:
                for v in ws:
                    if u+v!=v+u: return True
            return False
        A=False
        for e in idem:
            lower=[x for x in idem if x!=e and comp(x,e)==x and comp(e,x)==x]
            exposed=any(inC(comp(comp(p,e),q)) and not inC(comp(comp(p,x),q))
                        for x in lower for p in Ts for q in Ts)
            if exposed and noncomm(e): A=True;break
        # pair condition directly
        reach={0}; st=[0]
        while st:
            q=st.pop()
            for a in range(k):
                r=delta[q][a]
                if r not in reach: reach.add(r); st.append(r)
        def sep(p,q):  # some suffix separates (p accept, q reject)
            seen={(p,q)}; st=[(p,q)]
            while st:
                x,y=st.pop()
                if x in F and y not in F: return True
                for a in range(k):
                    z=(delta[x][a],delta[y][a])
                    if z not in seen: seen.add(z); st.append(z)
            return False
        def reset(p,q):
            seen={(p,q)}; st=[(p,q)]
            while st:
                x,y=st.pop()
                if x==q and y==q and (x,y)!=(p,q) or (x,y)==(q,q) and p==q: return True
                for a in range(k):
                    z=(delta[x][a],delta[y][a])
                    if z==(q,q): return True
                    if z not in seen: seen.add(z); st.append(z)
            return False
        def sq_reach(s):
            seen={s}; st=[s]
            while st:
                x,y=st.pop()
                for a in range(k):
                    z=(delta[x][a],delta[y][a])
                    if z not in seen: seen.add(z); st.append(z)
            return seen
        def branching(p,q):
            R=sq_reach((p,q)); scc=[v for v in R if (p,q) in sq_reach(v)]
            S=set(scc)
            for (x,y) in scc:
                labs=[a for a in range(k) if (delta[x][a],delta[y][a]) in S]
                if len(labs)>=2: return True
            return False
        Cc=any(sep(p,q) and reset(p,q) and branching(p,q) for p in reach for q in range(n) if p!=q)
        if A: pos+=1
        if A!=Cc: bad+=1; print('MISMATCH',delta,F,A,Cc)
    print(f'n={n} k={k} trials={trials} exponential={pos} mismatches={bad}')
for n,k,t in [(2,2,400),(3,2,400),(4,2,200),(3,3,150)]:
    run(n,k,t,n*10+k)
