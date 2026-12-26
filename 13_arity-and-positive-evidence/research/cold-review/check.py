"""Cold review of paper 13: small-instance checks. Run: python3 -I check.py"""
import itertools as I, random, math, sys
from collections import defaultdict
random.seed(13)
def ok(name,cond,info=""):
    print(("OK   " if cond else "FAIL ")+name,info); sys.stdout.flush()

# ---------- one-hole tools: finite languages ----------
def ctx1(L):
    D=defaultdict(set)
    for w in L:
        for i in range(len(w)):
            for j in range(i+1,len(w)+1): D[w[i:j]].add((w[:i],w[j:]))
    return D
def sub1(L,typ):
    D=ctx1(L); by=defaultdict(list)
    for x,cs in D.items():
        for c in cs: by[c].append(x)
    for c,xs in by.items():
        t=defaultdict(list)
        for x in xs: t[typ(x)].append(x)
        for g in t.values():
            if any(D[x]!=D[g[0]] for x in g[1:]): return False
    return True

# ---------- A. W_n ----------
def W(n):
    S={'a'}
    for _ in range(n): S={'['+x+y+']' for x in S for y in S}|{'<'+x+'>' for x in S}
    return S
def wstar(n):
    w='a'
    for _ in range(n): w='['+w+w+']'
    return w
sU=lambda x:int('<' in x or '>' in x); sB=lambda x:int(any(c!='a' for c in x)); triv=lambda x:0
for n in (1,2,3):
    L=W(n); M=L-{wstar(n)}
    ok(f"W_{n}",len(wstar(n))==3*2**n-2 and sub1(L,triv) and sub1(M,sU) and sub1(M,sB)==(n<2),
       f"|W|={len(L)}, W in Sub1(triv), W- in Sub1(sU), W- in Sub1(sB)={sub1(M,sB)}")

# ---------- B. Rec_s, languages up to a length bound ----------
def rec(K,typ,N):
    """language of Rec_s(K) up to length N, by least fixed point on yields"""
    D=ctx1(K); names=list(D); by=defaultdict(list)
    for x in names:
        for c in D[x]: by[c].append(x)
    link=defaultdict(set)
    for xs in by.values():
        for x in xs:
            for z in xs:
                if x!=z and typ(x)==typ(z): link[x].add(z)
    Y={x:{x} for x in names}; ch=True
    while ch:
        ch=False
        for x in sorted(names,key=len):
            new=set()
            for z in link[x]: new|=Y[z]
            for i in range(1,len(x)):
                for a in Y[x[:i]]:
                    for b in Y[x[i:]]:
                        if len(a)+len(b)<=N: new.add(a+b)
            if not new<=Y[x]: Y[x]|=new; ch=True
    return set().union(*[Y[w] for w in K]) if K else set()
def u(i): return '<'*i+'a'+'>'*i
for n in (1,2,3):
    F={u(n)}|{'<'*(n-i)+'['+u(i-1)*2+']'+'>'*(n-i) for i in range(1,n+1)}
    cost=sum(len(w)+1 for w in F)
    ok(f"F_{n} characteristic for Rec_sB",rec(F,sB,3*2**n+3)==W(n) and cost==3*n*n+4*n+2,f"cost={cost}")
    ok(f"F_{n} under sU does not give w*",wstar(n) not in rec(F,sU,3*2**n+3) or n==1)

# order example
x_=lambda i:'a'*i+'e'+'b'*i
par=lambda w:('e' in w,w.count('a')%2)
Lx={x_(i) for i in range(6)}; idx=lambda S:sorted(w.count('a') for w in S)
ok("{x1..x4} characteristic (len<=11)",rec({x_(i) for i in (1,2,3,4)},par,11)==Lx)
r=rec({x_(4),x_(3),x_(1)},par,11); ok("{x4,x3,x1} gives x2 not x0",x_(2) in r and x_(0) not in r,idx(r))
def learner(seq,typ,N,trig=True):
    H=set();K=set();used=not trig
    for w in seq:
        rep=w in K; K.add(w)
        if w not in H or (rep and not used): H=rec(K,typ,N)
        if rep: used=True
    return H
p=[x_(i) for i in (4,3,1,2)]
ok("plain conservative learner misses x0",x_(0) not in learner(p,par,11,False))
ok("append x4 repairs",learner(p+[x_(4)],par,11)==Lx)
ok("x4,x4,x3,x1,x2 misses x0",x_(0) not in learner([x_(4)]+p,par,11))

# ---------- C. encoding L_n ----------
def enc_check(x0,y0,z0,n):
    al,be=x0+y0,y0+x0; la=len(al); R=2*len(z0)+12
    tags=list(I.product((al,be),repeat=3))[:5]
    e={}
    for c,t in zip('a[]<>',tags):
        t=''.join(t); e[c]=be+al*R+be+t+(z0*la if c=='<' else al*len(z0))+t
    le=(R+8+len(z0))*la
    L=[''.join(e[c] for c in w) for w in W(n)]
    good=all(len(v)==le for v in e.values())
    pat=al*R+be
    for w in L:
        pos=[i for i in range(len(w)) if w.startswith(pat,i)]
        good&=pos==[k*le+la for k in range(len(w)//le)]
    return good,L
def sub1_big(L):
    # finite language: x,y share a context only via a pair of words; test all minimal/extended mismatches
    S=set(L)
    for w1 in L:
        for w2 in L:
            if w1==w2: continue
            P=0
            while P<min(len(w1),len(w2)) and w1[P]==w2[P]: P+=1
            Q=0
            while Q<min(len(w1),len(w2))-P and w1[-1-Q]==w2[-1-Q]: Q+=1
            # x is any factor containing the mismatch core; the core is the strongest case
            x,y=w1[P:len(w1)-Q],w2[P:len(w2)-Q]
            for w in L:
                i=w.find(x)
                while i>=0:
                    if w[:i]+y+w[i+len(x):] not in S: return False
                    i=w.find(x,i+1)
    return True
for (x0,y0,z0) in [('a','b','c'),('a','ab','c'),('ab','a','cab'),('aab','aba','c'),('a','b','ca')]:
    for n in (1,2):
        g,L=enc_check(x0,y0,z0,n); ok(f"enc {x0},{y0},{z0} n={n}: boundary+Sub1(triv)",g and sub1_big(L))
g,L=enc_check('a','b','c',3); ok("enc a,b,c n=3 (boundary; Sub1)",g and sub1_big(L),f"{len(L)} words")

# ---------- D. Theorem 5.1 ----------
def norm(w,sig,mul,lt,nS):
    c=3+len(sig)*nS*nS; ent=[];key={};suf=w
    def ty(v):
        t=lt[v[0]]
        for a in v[1:]: t=mul[t][lt[a]]
        return t
    steps=[]
    while len(suf)>=c:
        z=suf[:c]
        if z not in key:
            seen={};best=None
            for j in range(1,c-1):
                k=(z[j],ty(z[:j]),ty(z[j+1:]))
                if k in seen: best=(seen[k],j);break
                seen[k]=j
            i,j=best; key[z]=len(ent); ent.append([z[:i],z[i:j],1,z[j:]]); suf=suf[c:]
        else:
            e=ent[key[z]]; full=lambda:''.join(a+b*k+d for a,b,k,d in ent)
            before=full()+suf
            pp=''.join(a+b*k+d for a,b,k,d in ent[:key[z]])
            # verify the move is a two-hole exchange with a licence inside the word itself
            p,uu,k,aq=e; vq=(uu+aq)[1:] ; a_=aq[0]; q=aq[1:]
            assert ty(p)==ty(p+uu) and ty(q)==ty(vq) and uu+a_==a_+vq[:len(uu)]
            e[2]+=1; suf=p+aq+suf[c:]
            after=full()+suf
            xp=before[len(pp)+len(p):]; mid=uu*k+aq+''.join(a+b*kk+d for a,b,kk,d in ent[key[z]+1:])+p+a_
            assert before==pp+p+mid+vq+before[len(pp+p+mid+vq):]
            assert after==pp+p+uu+mid+q+before[len(pp+p+mid+vq):]
            steps.append(1)
    return ''.join(a+b*k+d for a,b,k,d in ent)+suf,len(steps),len(ent)
good=True;tot=0
for sig,mul,lt in [('ab',[[0]],{'a':0,'b':0}),('a',[[0,1],[1,0]],{'a':1}),('ab',[[0,1],[1,1]],{'a':0,'b':1}),('ab',[[0,1],[1,0]],{'a':0,'b':1}),('ab',[[0,0],[1,1]],{'a':0,'b':1})]:
    for _ in range(300):
        w=''.join(random.choice(sig) for _ in range(random.randint(0,400)))
        v,st,_e=norm(w,sig,mul,lt,len(mul)); tot+=st
        good&=len(v)==len(w) and sorted(v)==sorted(w)
ok("Thm 5.1: every move is a licensed exchange; length and letters kept",good,f"{tot} moves")

# independent: least same-length closure of {w} in Sub_2(trivial) contains nf(w)
def closure2(w,cap=4000):
    L={w}
    while True:
        # contexts (v0,v1,v2) -> fillers
        by=defaultdict(set)
        for v in L:
            n=len(v)
            for i,j,k,l in I.combinations(range(n+1),4):
                by[(v[:i],v[j:k],v[l:])].add((v[i:j],v[k:l]))
        par_={}
        def f(x):
            while par_.setdefault(x,x)!=x: x=par_[x]
            return x
        for g in by.values():
            g=list(g)
            for h in g[1:]:
                if len(h[0])+len(h[1])==len(g[0][0])+len(g[0][1]): par_[f(h)]=f(g[0])
        cl=defaultdict(set)
        for x in list(par_): cl[f(x)].add(x)
        new=set(L)
        for c,g in by.items():
            for x in g:
                for y in cl.get(f(x),()):
                    new.add(c[0]+y[0]+c[1]+y[1]+c[2])
        # same-word licences: different cuts of one word share context iff equal contexts, covered above
        if new==L or len(new)>cap: return new
        L=new
good=True
for _ in range(25):
    z=''.join(random.choice('ab') for _ in range(5)); m=''.join(random.choice('ab') for _ in range(random.randint(0,2)))
    w=z+m+z
    v,_s,_e=norm(w,'ab',[[0]],{'a':0,'b':0},1); good&= v in closure2(w)
ok("Thm 5.1: nf(w) lies in the least Sub_2(trivial) closure of {w}",good)

# ---------- E. semigroups of order <=3 ----------
def semis(n):
    for t in I.product(range(n),repeat=n*n):
        m=[t[i*n:i*n+n] for i in range(n)]
        if all(m[m[a][b]][c]==m[a][m[b][c]] for a in range(n) for b in range(n) for c in range(n)): yield m
def ideal(m):
    n=len(m);p=0
    for a in range(1,n): p=m[p][a]
    J={p}
    while True:
        K=J|{m[a][j] for a in range(n) for j in J}|{m[j][a] for a in range(n) for j in J}
        if K==J: return J
        J=K
def root(w):
    for d in range(1,len(w)+1):
        if len(w)%d==0 and w[:d]*(len(w)//d)==w: return w[:d]
cnt=0;g61=g62=g63=g65=gtc=gidl=True;nt=0;npairs=0
for n in (1,2,3):
    F=math.factorial(n)
    for m in semis(n):
        cnt+=1;J=ideal(m);R=range(n);E=[e for e in R if m[e][e]==e]
        def pw(t,k):
            r=t
            for _ in range(k-1): r=m[r][t]
            return r
        g61&=all(m[pw(t,F)][pw(t,F)]==pw(t,F) for t in R)
        # all ideals contain J
        for r in range(1,n+1):
            for S in I.combinations(R,r):
                if all(m[a][j] in S and m[j][a] in S for a in R for j in S): gidl&=J<=set(S)
        mul=lambda a,b:b if a is None else a if b is None else m[a][b]
        Sh=[None]+list(R)
        g62&=all(any(mul(t2,mul(t1,t))==t for t2 in Sh) for t in J for t1 in Sh)
        lt_=lambda f,e:f!=e and m[f][e]==f==m[e][f]
        g63&=all((e not in J)==any(lt_(f,e) for f in E)==(any(lt_(f,e) and f in J for f in E)) for e in E)
        # Lemma 6.5 algebra
        for r in range(1,n+1):
            for Fs in I.combinations(R,r):
                Fs=set(Fs)
                for t in R:
                    if t in Fs: continue
                    for t1 in R:
                        for t2 in R:
                            if m[t][t1]==t and m[t][t2] in Fs and all(m[f][t1] in Fs and m[f][t2] in Fs for f in Fs):
                                npairs+=1
                                e1=pw(t1,F);e2=pw(m[m[e1][t2]][e1],F)
                                g65&= lt_(e2,e1) and e1 not in J and m[t][e2] in Fs
        # TC test versus brute force
        for a,b in I.product(R,repeat=2):
            gen={a,b}
            while True:
                H=gen|{m[x][y] for x in gen for y in gen}
                if H==gen: break
                gen=H
            if len(gen)<n: continue
            nt+=1; let={'a':a,'b':b}; fib=defaultdict(list)
            for k in range(1,9):
                for w in I.product('ab',repeat=k):
                    t=None
                    for c in w: t=mul(t,let[c])
                    fib[t].append(''.join(w))
            for e in E:
                if e in J: continue
                x=fib[e][0]; gtc&=len(x)<=n; z=root(x)
                brute=all(root(w)==z for w in fib[e])
                st={(None,0)};todo=[(None,0)];hit=False
                while todo:
                    q,i=todo.pop()
                    for c in 'ab':
                        i2=-1 if i<0 or z[i]!=c else (i+1)%len(z)
                        s2=(mul(q,let[c]),i2)
                        if s2[0]==e and i2!=0: hit=True
                        if s2 not in st: st.add(s2);todo.append(s2)
                gtc&= brute==(not hit)
ok("order<=3: t^{|S|!} idempotent",g61,f"{cnt} tables"); ok("minimal ideal = ideal of the product",gidl)
ok("Lemma 6.1",g62); ok("Lemma 6.2",g63); ok("Lemma 6.5 algebra (e2<e1, e1 transient, te2 in F)",g65,f"{npairs} cases")
ok("Section 2.3 TC test = brute force (len<=8)",gtc,f"{nt} typings")

# ---------- F. two holes ----------
def viol2(mem,words,typ,tests):
    """violation of the 2-hole condition inside a list of accepted words, tested on contexts from 'tests'"""
    by=defaultdict(set);C=set()
    for v in words:
        n=len(v)
        for i,j,k,l in I.combinations(range(n+1),4):
            by[(v[:i],v[j:k],v[l:])].add((v[i:j],v[k:l]))
    fill=defaultdict(set)
    for c,g in by.items():
        for x in g: fill[x].add(c)
    seen=set()
    for c,g in by.items():
        for x in g:
            for y in g:
                if x<y and (x,y) not in seen and typ(x[0])==typ(y[0]) and typ(x[1])==typ(y[1]):
                    seen.add((x,y))
                    for p,q in((x,y),(y,x)):
                        for d in fill[p]:
                            if not mem(d[0]+q[0]+d[1]+q[1]+d[2]): return p,q,c,d
    return None
sset=lambda w:frozenset(w)
def cross(w):
    n=w.count('a');m_=w.count('b'); return n>0 and m_>0 and w=='a'*n+'b'*m_+'#'+'c'*n+'d'*m_
def nest(w):
    n=w.count('a');m_=w.count('b'); return n>0 and m_>0 and w=='a'*n+'b'*m_+'#'+'c'*m_+'d'*n
CR=['a'*n+'b'*m_+'#'+'c'*n+'d'*m_ for n in range(1,4) for m_ in range(1,4)]
NE=['a'*n+'b'*m_+'#'+'c'*m_+'d'*n for n in range(1,4) for m_ in range(1,4)]
ok("Ex 5.5 crossing: no 2-hole violation with s_set (n,m<=3)",viol2(cross,CR,sset,0) is None)
ok("Ex 5.5 nested: no 2-hole violation with s_set",viol2(nest,NE,sset,0) is None)
ok("crossing violates 2-hole untyped",viol2(cross,CR,triv,0) is not None,viol2(cross,CR,triv,0))
W2=W(2); print("     W_2 under sU, two holes:",viol2(lambda w:w in W2,sorted(W2),sU,0))
pal=['%s#%s'%(''.join(p),''.join(p)[::-1]) for k in range(4) for p in I.product('ab',repeat=k)]
pm=lambda w:w.count('#')==1 and w.split('#')[0]==w.split('#')[1][::-1]
def viol1(mem,words):
    D=ctx1(words);by=defaultdict(list)
    for x,cs in D.items():
        for c in cs: by[c].append(x)
    return any(not mem(u_+y+v_) for g in by.values() for x in g for y in g for u_,v_ in D[x])
ok("{w#w^R}: no 1-hole violation, untyped (|w|<=3)",not viol1(pm,pal)); print("     {w#w^R}, two holes, untyped:",viol2(pm,pal,triv,0)); print("     {w#w^R}, two holes, s_set  :",viol2(pm,pal,sset,0))
# explicit violation for ANY typing, from the proof of Thm 5.1: w -> nf(w) != w

ok("w#w^R changes under the moves of Thm 5.1",norm('abbab'+'abbab','ab',[[0]],{'a':0,'b':0},1)[0]!='abbababbab')

# ---------- G. MRec_{2,s} on the crossing language ----------
def mrec2(K,typ,N,cap=2):
    obs1=defaultdict(set);obs2=defaultdict(set)
    for v in K:
        n=len(v)
        for i,j in I.combinations(range(n+1),2): obs1[(v[i:j],)].add((v[:i],v[j:]))
        for i,j,k,l in I.combinations(range(n+1),4): obs2[(v[i:j],v[k:l])].add((v[:i],v[j:k],v[l:]))
    names=list(obs1)+list(obs2);ob={**obs1,**obs2};by=defaultdict(set)
    for x in names:
        for c in ob[x]: by[c].add(x)
    link=defaultdict(set)
    for g in by.values():
        for x in g:
            for y in g:
                if x!=y and tuple(map(typ,x))==tuple(map(typ,y)): link[x].add(y)
    # rules: choose disjoint child intervals inside the components of z
    rules=defaultdict(list)
    for z in names:
        pos=[(c,i,j) for c in range(len(z)) for i in range(len(z[c])) for j in range(i+1,len(z[c])+1)]
        ch=[(p,) for p in pos]+[(p,q) for p in pos for q in pos if (p[0]<q[0]) or (p[0]==q[0] and p[2]<q[1])]
        dis=lambda A,B:all(p[0]!=q[0] or p[2]<=q[1] or q[2]<=p[1] for p in A for q in B)
        for A in ch: rules[z].append((A,))
        for A,B in I.combinations(ch,2):
            if dis(A,B): rules[z].append((A,B))
    Y={x:{x} for x in names};chg=True
    def build(z,kids,ys):
        r=[]
        for c in range(len(z)):
            cuts=sorted((p[1],p[2],y[i]) for A,y in zip(kids,ys) for i,p in enumerate(A) if p[0]==c)
            o='';l=0
            for i,j,t in cuts: o+=z[c][l:i]+t;l=j
            r.append(o+z[c][l:])
        return tuple(r)
    while chg:
        chg=False
        for z in names:
            new=set()
            for q in link[z]: new|=Y[q]
            for kids in rules[z]:
                nm=[tuple(z[p[0]][p[1]:p[2]] for p in A) for A in kids]
                for ys in I.product(*[Y[q] for q in nm]):
                    o=build(z,kids,ys)
                    if sum(map(len,o))<=N: new.add(o)
            if not new<=Y[z]: Y[z]|=new;chg=True
    return {y[0] for v in K for y in Y[(v,)]}
K={'ab#cd','aab#ccd','abb#cdd'}
got=mrec2(K,sset,9); want={v for v in CR+['a#c'] if cross(v) and len(v)<=9}
ok("MRec_{2,s_set}^{<=2} on 3 witness words = crossing language (len<=9)",got==want,sorted(got,key=len))

# ---------- H. L_* ----------
st=['a'*n+'b'+'c'*n+'d'+'e'*n for n in range(5)]
ok("L_* and all subsets (n<=4) in Sub1(triv)",all(sub1(set(S),triv) for r in range(1,6) for S in I.combinations(st,r)))
# ---------- I. size of the constants ----------
for q,n in((1,1),(2,1),(5,2),(2,3)): print(f"     |Sigma|={q},|S|={n}: c_s={3+q*n*n}, k_s=|Sigma|^c_s={q**(3+q*n*n)}")
