"""L = {a^i b^j c^i d^j : i>=1, j>=0}, typing = set of letters, f = 2.
Grammar with empty components: A->(a,c)|(a x1,c x2), B->(e,e)|(b y1,d y2), S->x1 y1 x2 y2.
When B yields (e,e) the two components of A are joined. Build the sample from
names and contexts for the patterned nonterminals and test MRec_{2,s}."""
import re, itertools
LMAX=10
def inL(w):
    m=re.fullmatch(r'(a+)(b*)(c+)(d*)',w); return bool(m) and len(m[1])==len(m[3]) and len(m[2])==len(m[4])
typ=lambda t: tuple(frozenset(x) for x in t)
def sample():
    S=set()
    # patterned nonterminals: (context with holes '_', name, right sides evaluated on names)
    A2=('_b_d',('a','c')); A1=('_',('ac',)); B2=('a_c_',('b','d'))
    def fill(E,u):
        p=E.split('_'); r=p[0]
        for x,q in zip(u,p[1:]): r+=x+q
        return r
    for E,rhs in [(A2[0],[('a','c'),('aa','cc')]),(A1[0],[('ac',),('aacc',)]),(B2[0],[('b','d'),('bb','dd')]),('_',[('ac',),('abcd',)])]:
        for u in rhs: S.add(fill(E,u))
    return S
def rec(K):
    obs={}
    for w in K:
        n=len(w)
        for i in range(n):
            for j in range(i+1,n+1):
                obs.setdefault((w[i:j],),set()).add((w[:i],w[j:]))
                for k in range(j+1,n):
                    for l in range(k+1,n+1):
                        obs.setdefault((w[i:j],w[k:l]),set()).add((w[:i],w[j:k],w[l:]))
    U={x:[z for z in obs if len(z)==len(x) and z!=x and typ(z)==typ(x) and obs[x]&obs[z]] for x in obs}
    D={}
    for z in obs:
        L=[]; n=sum(map(len,z))
        for lab in itertools.product((0,1,2),repeat=n):
            tpl=[];ch={1:[],2:[]};pos=0
            for comp in z:
                t=[];prev=0
                for c in comp:
                    g=lab[pos];pos+=1
                    if g==0:t.append(c)
                    elif g==prev: ch[g][-1]+=c
                    else: ch[g].append(c);t.append((g,len(ch[g])-1))
                    prev=g
                tpl.append(t)
            if len(ch[1])>2 or len(ch[2])>2 or (ch[2] and not ch[1]): continue
            kids=[tuple(ch[g]) for g in (1,2) if ch[g]]
            if kids==[z]: continue
            L.append((tpl,kids))
        D[z]=L
    Y={z:set() for z in obs}; ch=True
    while ch:
        ch=False
        for z in obs:
            new=set()
            for x in U[z]: new|=Y[x]
            for tpl,kids in D[z]:
                for ys in itertools.product(*[Y[k] for k in kids]):
                    if sum(len(c) for y in ys for c in y)>LMAX: continue
                    o=tuple(''.join(e if isinstance(e,str) else ys[e[0]-1][e[1]] for e in t) for t in tpl)
                    if sum(map(len,o))<=LMAX:new.add(o)
            if not new<=Y[z]: Y[z]|=new; ch=True
    return {y[0] for w in K for y in Y[(w,)]}
K=sample(); print(sorted(K)); got=rec(K)
want={'a'*i+'b'*j+'c'*i+'d'*j for i in range(1,6) for j in range(6) if 2*(i+j)<=LMAX}
print('exact up to length',LMAX,':',got==want,len(got),'extra',sorted(got-want)[:5],'missing',sorted(want-got)[:5])
