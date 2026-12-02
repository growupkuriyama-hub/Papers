"""Independent exact finite checks, Python standard library only.
Tokens are tuples, so e.g. a1 and p12 are single terminal symbols.
Run: python independent.py
"""
from collections import defaultdict
from itertools import product, combinations
from random import Random

E=()
def w(*tokens): return tuple(tokens)
def cat(*sets): return {sum(v, E) for v in product(*sets)}
def one(x): return {(x,)}

class Contexts:
    def __init__(self,L):
        self.L=L
        self.byword=defaultdict(set)
        self.bycontext=defaultdict(set)
        for s in L:
            for i in range(len(s)+1):
                for j in range(i,len(s)+1):
                    c=(s[:i],s[j:]); x=s[i:j]
                    self.byword[x].add(c); self.bycontext[c].add(x)
    def d(self,x): return self.byword.get(x,set())
    def common(self,K):
        # None represents all contexts (empty kernel).
        if not K: return None
        return set.intersection(*(self.d(x) for x in K))
    def extent(self,C):
        if C is None: return set() # all contexts: impossible for finite L, nonempty alphabet
        if not C: return None # universal Sigma*, not a finite set
        return set.intersection(*(self.bycontext.get(c,set()) for c in C))
    def close(self,K): return self.extent(self.common(K))

def rhs_language(rhs,X):
    return cat(*(X[s] if s in X else one(s) for s in rhs))
def verify_spp(P,I,L,X):
    for a,rules in P.items():
        for rhs in rules:
            if X[a] is None: continue
            parts=[X[s] if s in X else one(s) for s in rhs]
            if any(v==set() for v in parts): continue
            # A nonempty product with a universal factor is infinite.
            assert all(v is not None for v in parts), (a,rhs,'infinite RHS')
            assert cat(*parts)<=X[a], (a,rhs)
    assert all(X[a] is not None for a in I)
    assert set().union(*(X[a] for a in I))==L

def yields(P):
    X={a:set() for a in P}
    while True:
        Y={a:X[a].union(*(rhs_language(rhs,X) for rhs in rules)) for a,rules in P.items()}
        if X==Y: return X
        X=Y

def size(P,C):
    return (len(P),max((len(rhs) for rs in P.values() for rhs in rs),default=0),max((len(p)+len(q) for cs in C.values() for p,q in cs),default=0),sum(1+len(rhs) for rs in P.values() for rhs in rs)+sum(1+len(p)+len(q) for cs in C.values() for p,q in cs))

def split(n):
    P={'S':{w('A','C'),w(f'P{n}','k1'),w(f'Q{n}','k2'),w('a1',f'R{n}'),w('a2',f'U{n}')},'A':{w('a1'),w('a2')},'C':{w('k1'),w('k2')}}
    K={'S':{w('a1','k1')},'A':{w('a1'),w('a2')},'C':{w('k1'),w('k2')}}
    C={'S':{(E,E)},'C':{(w('a1'),E),(w('a2'),E)}}
    for f,marker,base,edge,left in [('P','p','a','k1',False),('Q','q','a','k2',False),('R','r','b','a1',True),('U','s','b','a2',True)]:
        for i in range(n+1):
            a=f'{f}{i}'; m=f'{marker}{i}'
            P[a]={w(m),w(base) if i==0 else w(f'{f}{i-1}',f'{f}{i-1}')}
            K[a]=one(m)
            markers=tuple(f'{marker}{j}' for j in range(i,n))
            C[a]={(w(edge)+markers[::-1],E) if left else (E,markers+w(edge))}
    Y=yields(P); L=Y['S']; D=Contexts(L)
    X={a:D.close(k) for a,k in K.items()}
    extra_top={f'P{n}':{w('a1'),w('a2')},f'Q{n}':{w('a1'),w('a2')},f'R{n}':{w('k1'),w('k2')},f'U{n}':{w('k1'),w('k2')}}
    for a in P: assert X[a]==Y[a]|extra_top.get(a,set()), (a,X[a],Y[a])
    assert all(X[a]!=Y[a] for a in extra_top)
    print(f'4.8 n={n}: FALSE literal top closure equalities; extras={[(a,sorted(v)) for a,v in extra_top.items()]}')
    verify_spp(P,{'S'},L,X)
    assert len(P)==4*n+7 and max(len(r) for rs in P.values() for r in rs)==2 and max(len(e) for k in K.values() for e in k)==2
    x=w(*('a',)*2**n); z=w(*('b',)*2**n)
    assert Y[f'P{n}']&Y[f'Q{n}']=={x} and Y[f'R{n}']&Y[f'U{n}']=={z}
    DA=D.common(K['A']); DC=D.common(K['C'])
    assert DA=={(E,w('k1')),(E,w('k2')),(E,z)} and DC=={(w('a1'),E),(w('a2'),E),(x,E)}
    # Enumerate all possible nonempty sets of compatible short contexts;
    # empty set gives universal component and fails AC since L finite.
    def options(Ds,bound):
        v=sorted(c for c in Ds if sum(map(len,c))<=bound)
        return [D.extent(set(s)) for k in range(1,len(v)+1) for s in combinations(v,k)]
    Aopts=options(DA,2**n-1); Copts=options(DC,2**n-1)
    assert all(not cat(a,c)<=L for a,c in product(Aopts,Copts))
    assert all(D.d(g)!=DA for g in X['A']) and all(D.d(g)!=DC for g in X['C'])
    P2={a:rs.copy() for a,rs in P.items() if a!='A'}; P2['S'].remove(w('A','C')); P2['S'].update({w('a1','C'),w('a2','C')})
    X2={a:D.extent(cs) for a,cs in C.items()}; Y2=yields(P2)
    assert Y2['S']==L and X2['C']=={w('k1'),w('k2'),z}
    for a in P2:
        extra={'P'+str(n):{w('a1'),w('a2')},'Q'+str(n):{w('a1'),w('a2')},'R'+str(n):{w('k1'),w('k2')},'U'+str(n):{w('k1'),w('k2')},'C':{z}}.get(a,set())
        assert X2[a]==Y2[a]|extra, a
    verify_spp(P2,{'S'},L,X2)
    assert size(P2,C)[:3]==(4*n+6,2,n+1)
    print(f'4.8 n={n}: |V|={len(L)}, |N|={len(P)}, kernel SPP all {len(X)} corrected components OK; common contexts 3+3; short A/C pairs rejected {len(Aopts)*len(Copts)}; nonprincipal A,C OK; new grammar (N,rho,ell)={size(P2,C)[:3]} all {len(X2)} components and SPP OK')

def tagged(n):
    P={'U0':{w('a')}}
    for i in range(1,n+1):
        u=f'U{i-1}'; m=f'M{i-1}'
        if i<n: P[f'U{i}']={w('[',u,u,']')}
        P[f'M{i}']={w('<',u,'>')}
        if i>1: P[f'M{i}'].update({w('[',m,u,']'),w('[',u,m,']'),w('[',m,m,']'),w('<',m,'>')})
    Y=yields(P)
    def tag(i,c): return (c,)+('a',)*i+(c,)
    P['S']={w(f'M{n}')}|{tag(i,'#')+w(f'M{i}') for i in range(1,n+1)}|{tag(i,'$')+w(f'U{i}') for i in range(n)}
    C={'S':{(E,E)}}|{f'M{i}':{(tag(i,'#'),E)} for i in range(1,n+1)}|{f'U{i}':{(tag(i,'$'),E)} for i in range(n)}
    Y=yields(P); L=Y['S']; D=Contexts(L)
    X={a:D.extent(cs) for a,cs in C.items()}; assert X==Y
    verify_spp(P,{'S'},L,X)
    sizes=size(P,C); assert sizes==(2*n+1,n+3,n+2,2*n*n+42*n-19)
    hcost=sum(len(r)+1 for a,rs in P.items() if a!='S' for r in rs)
    scost=sum(len(r)+1 for r in P['S']); ccost=sum(len(p)+len(q)+1 for cs in C.values() for p,q in cs)
    assert (hcost,scost,ccost)==(28*n-22,n*n+8*n+2,n*n+6*n+1)
    W=w('a')
    for _ in range(n): W=w('[')+W+W+w(']')
    T=w('<','a','>')+(']',)*(n-1); Tc=w('[','a','a',']')+(']',)*(n-1)
    assert W[-len(Tc):]==Tc; R=W[:-len(Tc)]
    exc={v[:-len(T)] for v in L if v[-len(T):]==T and v[:-len(T)]+Tc not in L}
    assert exc=={R,tag(n,'#')+R}
    assert len(R)==3*2**n-n-5 and R+T in L and R+Tc not in L
    assert n==1 or (R and all(not x or x[0]!=R[0] for x in exc-{R}))
    print(f'6.10 n={n}: |L|={len(L)}, components={len(X)}, sizes={sizes}, total breakdown={hcost,scost,ccost}, |R|={len(R)}, Rprime={sorted("".join(x) for x in exc)}; '+('n=1 outside lower-bound lemma' if n==1 else 'all hypotheses OK'))

def principal_check(P,I,K,tag):
    Y=yields(P); L=set().union(*(Y[a] for a in I)); D=Contexts(L)
    X={a:D.close(k) for a,k in K.items()}
    verify_spp(P,I,L,X)
    rho=max((len(r) for rs in P.values() for r in rs),default=0)
    kap=max((len(e) for k in K.values() for e in k),default=0)
    B=2*len(P)*rho*max(kap,1)
    truncated=0
    for t,ds in D.byword.items():
        short={c for c in ds if sum(map(len,c))<=B}
        truncated+=short!=ds
        assert D.extent(short)==D.extent(ds), (tag,t,B)
    # For any nonfactor D(t)=empty, equality universally true; explicit fresh token if available.
    assert D.extent(D.d(w('nonfactor')))==D.extent(set()) is None
    return len(D.byword),truncated,B,len(L)

def principal():
    rng=Random(4709); cases=0; tests=0; trunc=0; mult=0; emptykern=0; k0=0
    for _ in range(250):
        n=rng.randint(1,5); names=[f'A{i}' for i in range(n)]; P={}
        for i,a in enumerate(names):
            syms=['a','b']+names[:i]
            rs={tuple(rng.choice(syms) for _ in range(rng.randrange(3))) for j in range(rng.randint(0,3))}
            if rng.randrange(4)==0: rs.add(w(a)) # harmless unit loop
            P[a]=rs
        I={names[-1]}|{a for a in names if rng.randrange(5)==0}
        Y=yields(P); L=set().union(*(Y[a] for a in I)); D=Contexts(L)
        # Kernels generating the same closed components as the exact yields;
        # use random deletion to diversify cardinalities, including empty kernels.
        K={a:Y[a].copy() for a in P}
        for a in P:
            order=sorted(K[a]); rng.shuffle(order)
            target=D.close(K[a])
            for e in order:
                if rng.randrange(2) and D.close(K[a]-{e})==target: K[a].remove(e)
        r=principal_check(P,I,K,'random'); cases+=1; tests+=r[0]; trunc+=r[1]
        mult+=any(len(k)>1 for k in K.values()); emptykern+=any(not k for k in K.values()); k0+=not any(e for k in K.values() for e in k)
    # A finite grammar where genuinely long contexts are removed by B.
    P={'A0':{w('a')}}
    for i in range(1,4): P[f'A{i}']={w(f'A{i-1}',f'A{i-1}',f'A{i-1}'),w(f'p{i}')}
    K={'A0':one('a')}|{f'A{i}':one(f'p{i}') for i in range(1,4)}
    r=principal_check(P,{'A3'},K,'ternary'); assert r[1]>0
    print(f'4.7 random seed=4709: accepted {cases}/250 finite grammars, {tests} distinct factor tests summed, truncated={trunc}, multiword cases={mult}, empty-kernel cases={emptykern}, kappa=0 cases={k0}')
    print(f'4.7 targeted ternary: factors={r[0]}, genuinely truncated={r[1]}, B={r[2]}, |L|={r[3]}')
    for P,I,K in [({'S':{E}}, {'S'}, {'S':{E}}),({'S':set()},{'S'},{'S':set()}),({'S':{E,w('S')}},{'S'},{'S':{E}}),({'S':{w('A')},'A':{w('S'),E}},{'S'},{'S':{E},'A':{E}})]:
        print('4.7 edge',P,principal_check(P,I,K,'edge'))

if __name__=='__main__':
    for n in range(1,4): split(n)
    for n in range(1,5): tagged(n)
    principal()
