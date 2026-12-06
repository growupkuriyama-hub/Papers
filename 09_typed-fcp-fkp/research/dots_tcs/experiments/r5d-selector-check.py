"""Stress checks for the selector and guarded quota, not an exhaustive theorem prover."""
from itertools import combinations, product
from pathlib import Path
from random import Random
src=Path(__file__).with_name('r5n-sat-role-check.py').read_text()
exec(src.split('\nfor k in (2,3):')[0])

def data(n,F,k):
    L,B,X,ps,C=instance(n,F,k)
    aug={'yu'}|{'y'+z for z in list(X.values())+list(ps.values())+C}
    L=L|aug|{'gy'}
    B=B|{'gy'}
    W0=L-{'uv'}-{z+'v' for z in X.values()}
    return L,B,X,ps,C,W0

def check_profiles(F,k,rng):
    L,B,X,ps,C,W0=data(1,F,k)
    alf=set(''.join(L)); count=0
    # Omitted q at full alphabet excludes left u, right v, and left y.
    allowed=sorted(w for w in L if w[-1]!='v' and w[0]!='y' and w!='jk')
    for mask in range(1<<len(allowed)):
        P={'jk'}|{w for i,w in enumerate(allowed) if mask>>i&1}
        if set(''.join(P)) != alf: continue
        H=role_fast(L,P,k)
        if 'uv' in H: continue
        count+=1
        for x in X.values():
            assert (x+'v' in H)==any(w[0]==x for w in P)
        if W0<=H:
            active={l for l,x in X.items() if any(w[0]==x for w in P)}
            assert all(-l not in active for l in active)
            assert all(set(c)&active for c in F)
    # Tests pools that can trigger q through y, v, or lack of poisons.
    exact_trigger=0
    for _ in range(400):
        P={w for w in sorted(L) if rng.randrange(2)}
        if set(''.join(P))==alf:
            H=role_fast(L,P,k)
            if 'uv' in H:
                assert all(x+'v' in H for x in X.values())
                exact_trigger+=1
    # Simulate an actual marker-last history with the literal learner for a satisfying formula.
    for t in (1,-1):
        if not all(t in c for c in F): continue
        P=B|{X[t]+ps[frozenset((t,))]}|{X[t]+z for z in C}
        D=E=H=frozenset()
        for w in [*sorted(P-{'jk'}),'jk',*sorted(W0),X[t]+'v','jk','jk']:
            D=D|{w}; E=E if D<=H else D
            H=literal(L,E,D,1,k)
        assert E==P and H==W0|{X[t]+'v'}
    return count, exact_trigger

def canon_truth(cnf,T):
    return all(T & set(c) for c in cnf)

def flagged(n,m,Phi):
    # a_i=i, b_i=n+i, Y_j=2n+j, gap flags 2n+m+i, main e=3n+m+1.
    e=3*n+m+1
    gs=[2*n+m+i for i in range(1,n+1)]
    F=[(e,*gs)]
    for i,g in enumerate(gs,1):
        F.extend(((-g,-i),(-g,-(n+i)),(-e,i,n+i),(-e,-i,-(n+i))))
    F.extend((-e,*c) for c in Phi)
    return F,e

def check_budget(n,m,Phi):
    F,e=flagged(n,m,Phi)
    sat=[]
    for bits in product((-1,1),repeat=e):
        T={i*s for i,s in enumerate(bits,1)}
        if canon_truth(F,T):
            sat.append(T & set(range(1,2*n+1)))
    cases=0; successes=0
    for s in range(n+1):
        for U in combinations(range(1,2*n+1),s):
            U=set(U); cases+=1
            expected=any(not (U&{i,n+i}) for i in range(1,n+1))
            if not expected:
                partial={i if i in U else -i for i in range(1,n+1)}
                expected=any(canon_truth(Phi,partial|{(2*n+j)*b for j,b in enumerate(bits,1)})
                             for bits in product((-1,1),repeat=m))
            assert expected==any(U<=T for T in sat),(F,U)
            successes+=not expected
    return cases,successes

rng=Random(251206)
for k in (2,3):
    for F in ((),((1,),),((-1,),),((1,),(-1,))):
        print('selector',k,F,'omitting pools / sampled triggering pools',check_profiles(F,k,rng),flush=True)

total=0; successes=0
for n,m in ((1,1),(2,1),(2,2),(3,1)):
    vars=list(range(1,n+1))+list(range(2*n+1,2*n+m+1))
    for rep in range(30):
        F=[tuple(t*rng.choice((-1,1)) for t in rng.sample(vars,rng.randint(1,min(3,len(vars)))))
           for j in range(rng.randint(1,8))]
        u,v=check_budget(n,m,F)
        total+=u; successes+=v
print('120 guarded CNFs, budget-feasible option sets:',total,'with no satisfying extension:',successes,
      'seed 251206',flush=True)
