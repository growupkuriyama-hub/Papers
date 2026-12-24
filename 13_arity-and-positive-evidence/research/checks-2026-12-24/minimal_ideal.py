# independent finite checks for the shortened one-hole argument
import itertools,random,math
random.seed(1)
def gen(gs,n):
    S=set(gs);fr=list(S)
    while fr:
        x=fr.pop()
        for g in gs:
            y=tuple(g[i] for i in x)   # right action: x then g
            if y not in S: S.add(y);fr.append(y)
    return S
mul=lambda x,y: tuple(y[i] for i in x)
def ideal(S):
    r=min(len(set(x)) for x in S); J={x for x in S if len(set(x))==r}
    return J
def idem(x,S):
    y=x
    while mul(y,y)!=y: y=mul(y,x)
    return y
cnt=0;canc=0
for _ in range(400):
    n=random.randint(2,4); gs=[tuple(random.randrange(n) for _ in range(n)) for _ in range(random.randint(1,3))]
    S=gen(gs,n)
    if len(S)>60: continue
    J=ideal(S); cnt+=1
    # J really is the least ideal
    for x in list(J)[:3]:
        I={x}|{mul(a,x) for a in S}|{mul(x,a) for a in S}; I|={mul(mul(a,x),b) for a in S for b in S}
        assert I==J
    for x in J:
        for u in S:
            ux=mul(u,x); assert ux==ux and any(mul(t,ux)==x for t in S); canc+=1
print('semigroups',cnt,'cancellation instances',canc)
# short change into J: words over alphabet, F_s decided through primitive roots of short fibre words
def root(w):
    for d in range(1,len(w)+1):
        if len(w)%d==0 and w[:d]*(len(w)//d)==w: return w[:d]
tested=0;hitJ=0;hitw=0;typings=0
while typings<150:
    n=random.randint(2,3);k=2
    g=[tuple(random.randrange(n) for _ in range(n)) for _ in range(k)]
    S=gen(g,n);J=ideal(S)
    if len(S)>12 or J==S: continue
    ty={}
    ok=True
    fib={}
    for L in range(1,11):
        for w in itertools.product('ab',repeat=L):
            w=''.join(w); t=g[0] if w[0]=='a' else g[1]
            t = mul(ty[w[:-1]], g['ab'.index(w[-1])]) if L>1 else t
            ty[w]=t
            if mul(t,t)==t and t not in J: fib.setdefault(t,set()).add(root(w))
    if any(len(v)>1 for v in fib.values()): continue
    typings+=1
    def T(w):
        t=g['ab'.index(w[0])]
        for c in w[1:]: t=mul(t,g['ab'.index(c)])
        return t
    ws=[w for w in ty if len(w)<=4 and mul(ty[w],ty[w])==ty[w]]
    for w in ws:
        q=len(S)*len(w)+1
        for _ in range(6):
            zs=[w+''.join(random.choice('ab') for _ in range(random.randint(1,5)))+w if random.random()<.6 else w*random.randint(3,4) for _ in range(q)]
            p=None;inJ=False;st=[]
            tot=''
            good=False
            for z in zs:
                tot+=z; t=T(tot); st.append((t,len(tot)%len(w)))
                if t in J: good=True;hitJ+=1;break
            if not good:
                pw=False
                for i in range(q):
                    for j in range(i+1,q):
                        v=''.join(zs[i+1:j+1])
                        if st[i]==st[j]:
                            assert len(v)%len(w)==0 and v==w*(len(v)//len(w)),(w,zs,g); pw=True
                assert pw; hitw+=1
            tested+=1
print('typings',typings,'block sequences',tested,'reach J',hitJ,'power of w',hitw)
