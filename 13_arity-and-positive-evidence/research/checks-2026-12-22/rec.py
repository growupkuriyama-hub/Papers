import itertools, functools
N=13
def inL(w):
    import re
    m=re.fullmatch(r'(a*)([cde])(b*)',w)
    if not m or len(m[1])!=len(m[3]): return False
    n=len(m[1]); return {'c':n%2==0,'d':n%2==1,'e':True}[m[2]]
def s_typ(w): return (w.count('a')%2, frozenset(ch for ch in w if ch in 'cde'))
def s_triv(w): return 0
def rec(K,s):
    F=set(); ctx={}
    for w in K:
        for i in range(len(w)):
            for j in range(i+1,len(w)+1):
                x=w[i:j]; F.add(x); ctx.setdefault((w[:i],w[j:]),set()).add(x)
    par={x:x for x in F}
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for S in ctx.values():
        S=list(S)
        for x in S:
            for y in S:
                if s(x)==s(y): par[f(x)]=f(y)
    lang={}
    ch=True
    while ch:
        ch=False
        for x in F:
            C=f(x); cur=lang.setdefault(C,set())
            new=set()
            if len(x)==1: new.add(x)
            for k in range(1,len(x)):
                for u in lang.get(f(x[:k]),()):
                    for v in lang.get(f(x[k:]),()):
                        if len(u)+len(v)<=N: new.add(u+v)
            if not new<=cur: cur|=new; ch=True
    out=set()
    for w in K: out|=lang[f(w)]
    return out
Lset={w for n in range(N) for w in ('a'*n+x+'b'*n for x in 'cde') if len(w)<=N and inL(w)}
