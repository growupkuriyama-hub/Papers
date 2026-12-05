"""Finite adversarial tests of the exact verifier reduction (no staged input files)."""
from itertools import combinations,product
from pathlib import Path
from random import Random

code=Path(__file__).with_name('r5-joint-role-check.py').read_text()
exec(code.split("\nL=frozenset(('uv'")[0])

def role_fast(L,P,k):
    A=set(''.join(P))
    X={w[0] for w in P}; Y={w[1] for w in P}
    plus={a:{b for b in A if a+b in L} for a in A}
    minus={b:{a for a in A if a+b in L} for b in A}
    side={frozenset(plus[a]) for a in X}|{frozenset(minus[b]) for b in Y}
    Q=set(side)
    for j in range(1,k):
        new={q & s for q in Q for s in side if q & s}|Q
        if new==Q:
            break
        Q=new
    return frozenset(a+b for a in A for b in plus[a]
           if any(b in q and q<=plus[a] or a in q and q<=minus[b] for q in Q))

def instance(n, clauses, k):
    symbols={}; ps={}
    for i in range(1,n+1):
        symbols[i]=chr(0x100+i-1)
        symbols[-i]=chr(0x100+n+i-1)
    X=set(symbols)
    subsets=[frozenset(t) for j in range(1,k+1)
             for t in combinations(sorted(X),j)
             if all(-i not in t for i in t)]
    ps={t:chr(0x200+i) for i,t in enumerate(subsets)}
    alphabet_clauses=[chr(0x700+i) for i in range(len(clauses))]
    B={'jk','bu','bh','vz'}|{'g'+x for x in symbols.values()}
    B|={w for p in ps.values() for w in (p+'z','t'+p)}
    L=B|{'uv'}|{x+'v' for x in symbols.values()}
    L|={symbols[l]+p for t,p in ps.items() for l in t}
    L|={symbols[l]+c for C,c in zip(clauses,alphabet_clauses) for l in C}
    return frozenset(L),B,symbols,ps,alphabet_clauses

def probe(n,clauses,k,full_parse=False):
    L,B,X,ps,C=instance(n,clauses,k)
    W=L-{'uv'}
    good=0
    for val in product((-1,1),repeat=n):
        T={s*i for i,s in enumerate(val,1)}
        P=B|{X[l]+ps[frozenset((l,))] for l in T}
        P|={X[l]+c for A,c in zip(clauses,C) for l in T & set(A)}
        H=role_fast(L,P,k)
        assert 'uv' not in H
        assert (W<=H)==all(T & set(A) for A in clauses),(n,clauses,k,val)
        if W<=H:
            good+=1
            if full_parse:
                D=frozenset(); E=frozenset()
                out=frozenset()
                for w in [*sorted(P-{'jk'}),'jk']:
                    D=D|{w}; E=E if D<=out else D
                    out=literal(L,E,D,1,k)
                assert E==P and out==W
                for w in sorted(W)+['jk']*3:
                    D=D|{w}; E=E if D<=out else D
                    out=literal(L,E,D,1,k)
                    assert out==W
                assert literal(L,L,L,1,k)==L
    return good

def brute_one(clauses,k):
    L,B,X,ps,C=instance(1,clauses,k)
    W=L-{'uv'}
    # All pools that can omit uv exclude every v-right role and the u-left
    # role, since a full-alphabet state generates every edge incident to
    # either active endpoint in its correct role.
    other=sorted(w for w in W if w!='jk' and w[-1]!='v')
    A=set(''.join(L))
    count=0
    for mask in range(1<<len(other)):
        P={'jk'}|{w for i,w in enumerate(other) if mask>>i&1}
        if set(''.join(P))==A and role_fast(L,P,k)==W:
            count+=1
    return count

for k in (2,3):
    for clauses in (((1,),),((-1,),),((1,),(-1,)),()):
        a=probe(1,clauses,k,full_parse=True)
        b=brute_one(clauses,k)
        assert bool(a)==bool(b),(k,clauses,a,b)
        print('exhaustive one-bit pools:',k,clauses,'satisfying assignments',a,'bad pools',b,flush=True)
rng=Random(20261206)
count=0; assignment_tests=0
for k,n in ((2,2),(2,3),(3,3),(4,4)):
    for _ in range(60):
        clauses=[]
        for j in range(rng.randrange(1,9)):
            part=rng.sample(list(range(1,n+1)),rng.randrange(1,min(n,3)+1))
            clauses.append(tuple(x*rng.choice((-1,1)) for x in part))
        probe(n,clauses,k)
        count+=1; assignment_tests+=2**n
print('sampled formulas:',count,'canonical pools:',assignment_tests,'seed 20261206',flush=True)
