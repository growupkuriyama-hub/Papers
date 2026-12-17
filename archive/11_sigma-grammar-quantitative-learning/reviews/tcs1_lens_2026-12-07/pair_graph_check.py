# Independent check of Prop 4.3 (pair graph criterion) and of the idempotent/minimum-image facts used in Thm 6.1,
# over all onto algebras with one binary symbol and one leaf (value 0) on q=2,3 states.
from itertools import product
def compose(f,g): return tuple(f[g[i]] for i in range(len(g)))  # f after g
def run(q):
    A=range(q); stats=dict(onto=0,lg=0,agree=0,thm61_ok=0,nonlg=0)
    tables2=[]
    for tab in product(A,repeat=q*q):
        F=lambda x,y: tab[x*q+y]
        gen={0}; ch=True
        while ch:
            ch=False
            for x in list(gen):
                for y in list(gen):
                    v=F(x,y)
                    if v not in gen: gen.add(v); ch=True
        if len(gen)<q: continue
        stats['onto']+=1
        basic=set()
        for a in A:
            basic.add(tuple(F(x,a) for x in A)); basic.add(tuple(F(a,x) for x in A))
        S=set(basic); frontier=list(basic)
        while frontier:
            nf=[]
            for s in frontier:
                for g in basic:
                    for t in (compose(s,g),compose(g,s)):
                        if t not in S: S.add(t); nf.append(t)
            frontier=nf
        idem=[e for e in S if compose(e,e)==e]
        def is_group_local(e):
            M={compose(compose(e,s),e) for s in S}
            for x in M:
                p=x; seen=set()
                # idempotent power of x must be e
                while p not in seen:
                    seen.add(p); p=compose(p,x)
                # find idempotent in powers
                pw=x; ok=False
                for _ in range(len(M)+2):
                    if compose(pw,pw)==pw: ok=(pw==e); break
                    pw=compose(pw,x)
                if not ok: return False
            return True
        lg=all(is_group_local(e) for e in idem)
        # pair graph
        pairs=[(x,y) for x in A for y in A]
        succ={p:[(g[p[0]],g[p[1]]) for g in basic] for p in pairs}
        merge=set((x,x) for x in A); ch=True
        while ch:
            ch=False
            for p in pairs:
                if p not in merge and any(s in merge for s in succ[p]): merge.add(p); ch=True
        def on_cycle(p):
            st=list(succ[p]); seen=set()
            while st:
                u=st.pop()
                if u==p: return True
                if u in seen: continue
                seen.add(u); st.extend(succ[u])
            return False
        bad=any(p[0]!=p[1] and p in merge and on_cycle(p) for p in pairs)
        pg_lg=not bad
        stats['lg']+=lg; stats['agree']+=(lg==pg_lg)
        if q==2: tables2.append((''.join(map(str,tab)),lg))
        if not lg:
            stats['nonlg']+=1
            rho=min(len(set(s)) for s in S)
            es=[e for e in idem if len(set(e))>rho]
            ok=bool(es)
            if ok:
                e=es[0]; m=next(s for s in S if len(set(s))==rho)
                z=compose(compose(e,m),e)
                while compose(z,z)!=z: z=compose(z,compose(compose(e,m),e))
                ok = compose(e,z)==z and compose(z,e)==z and z!=e
                xs=[x for x in set(e) if z[x]!=x]
                ok = ok and bool(xs) and e[xs[0]]==xs[0] and e[z[xs[0]]]==z[xs[0]]
            stats['thm61_ok']+=ok
    return stats,tables2
for q in (2,3):
    st,t2=run(q); print(q,st)
    if q==2: print(t2)
