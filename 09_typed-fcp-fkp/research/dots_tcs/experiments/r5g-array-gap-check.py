"""R5G regression: compressed role pools, literal Dual, and succinct covers."""
from itertools import combinations, product
from pathlib import Path
from random import Random
src=Path(__file__).with_name('r5n-sat-role-check.py').read_text()
exec(src.split('\nfor k in (2,3):')[0])

def covering(n,k):
    pending={frozenset(i*b for i,b in zip(I,B))
             for t in range(min(k+1,n)+1)
             for I in combinations(range(1,n+1),t)
             for B in product((-1,1),repeat=t)}
    rows=[]
    while pending:
        r=frozenset()
        def score(part):
            return sum(1 << (k+1-len(a-part)) for a in pending
                       if not any(-q in part for q in a))
        for i in range(1,n+1):
            r=max((r|{i},r|{-i}),key=score)
        left={a for a in pending if not a<=r}
        assert len(left)<len(pending)
        rows.append(r)
        pending=left
    return rows

def data(n,F,k):
    rows=covering(n,k)
    X={i:chr(0x100+2*abs(i)+(i<0)) for i in range(-n,n+1) if i}
    Z={R:chr(0x200+i) for i,R in enumerate(rows)}
    C=[chr(0x300+i) for i in range(len(F))]
    base={'jk','bu','bh','vz','gy'}|{'g'+x for x in X.values()}
    base|={w for p in Z.values() for w in (p+'z','t'+p)}
    L=base|{'uv','yu'}|{'y'+x for x in [*X.values(),*Z.values(),*C]}
    L|={x+'v' for x in X.values()}|{X[l]+p for R,p in Z.items() for l in R}
    L|={X[l]+c for clause,c in zip(F,C) for l in clause}
    W=L-{'uv'}-{x+'v' for x in X.values()}
    return L,base,X,Z,C,W

rng=Random(120602)
canon=profiles=bad=literal_runs=0
for k in (2,3,4):
    for j in range(20):
        n=4
        F=[tuple(t*rng.choice((-1,1)) for t in rng.sample(range(1,n+1),rng.randint(1,3)))
           for _ in range(rng.randint(0,6))]
        L,base,X,Z,C,W=data(n,F,k)
        for signs in product((-1,1),repeat=n):
            A={i*b for i,b in enumerate(signs,1)}
            if not all(A&set(cl) for cl in F): continue
            P=base|{X[l]+next(p for R,p in Z.items() if l in R) for l in A}
            P|={X[l]+c for cl,c in zip(F,C) for l in set(cl)&A}
            want=W|{X[l]+'v' for l in A}
            assert role_fast(L,P,k)==want
            canon+=1
        for trial in range(100):
            allowed=sorted(w for w in L if trial%2 or (w[0]!='y' and w[1]!='v'))
            P={'jk'}|{w for w in allowed if rng.randrange(2)}
            if set(''.join(P))!=set(''.join(L)): continue
            H=role_fast(L,P,k)
            profiles+=1
            if W<=H and 'uv' in H:
                assert H==L
            elif W<=H:
                active={l for l,x in X.items() if any(w[0]==x for w in P)}
                assert all(-l not in active for l in active)
                assert all(active&set(c) for c in F)
                assert H==W|{X[l]+'v' for l in active}
                bad+=1
    # A genuine marker-last trace and later accepted positive text.
    L,base,X,Z,C,W=data(1,[(1,)],k)
    P=base|{X[1]+next(p for R,p in Z.items() if 1 in R),X[1]+C[0]}
    D=E=H=frozenset()
    for w in [*sorted(P-{'jk'}),'jk',*sorted(W),X[1]+'v','jk','jk']:
        D=D|{w}; E=E if D<=H else D
        H=literal(L,E,D,1,k)
    assert E==P and H==W|{X[1]+'v'}
    literal_runs+=1

n_cases=0
for _ in range(40):
    # Some DNFs are empty; some contain the empty term.
    m,n=4,3
    phi=[[tuple(v*rng.choice((-1,1)) for v in rng.sample(range(1,n+1),rng.randrange(n+1)))
          for _ in range(rng.randrange(4))] for _ in range(m)]
    F=[(-(n+1+i),*[-l for l in term]) for i,di in enumerate(phi) for term in di]
    points=[{v*b for v,b in enumerate(s,1)} for s in product((-1,1),repeat=n)]
    for mask in range(1<<m):
        I={i for i in range(m) if mask>>i&1}
        uncovered=any(not any(set(T)<=A for i in I for T in phi[i]) for A in points)
        # Unselected selector variables may all be false in a satisfying extension.
        sat=any(all(B&set(c) for c in F)
                for A in points
                for S in product((-1,1),repeat=m) if all(S[i]==1 for i in I)
                for B in [A|{(n+1+i)*S[i] for i in range(m)}])
        assert uncovered==sat
        n_cases+=1
print(f'{canon} canonical satisfying pools; {profiles} sampled full-alphabet pools, {bad} baseline-containing inexact')
print(f'{literal_runs} complete marker-last traces tested using literal Dual (rank 1, k=2,3,4)')
print(f'{n_cases} DNF selector/coverage checks including empty terms and empty DNFs, seed 120602')
