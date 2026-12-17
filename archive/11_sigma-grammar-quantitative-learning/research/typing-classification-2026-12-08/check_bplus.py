"""Independent finite controls for B+; run python3 -I check_bplus.py."""
from itertools import product, permutations
from collections import defaultdict
from math import gcd
from random import Random

def comp(x,y):
    return tuple(x[j] for j in y)

def translation_hull():
    maps=list(product(range(2),repeat=2))
    group=list(permutations(range(3)))
    one=tuple(range(3))
    ident=(tuple(range(2)),tuple(range(2)),one)
    def mul(x,y):
        l,r,g=x
        ll,rr,gg=y
        return comp(l,ll),comp(rr,r),comp(g,gg)
    S=list(product(maps,maps,group))
    K=[x for x in S if len(set(x[0]))==len(set(x[1]))==1]
    n=0
    for x,y in product(S,repeat=2):
        xy=mul(x,y)
        assert xy[2]==comp(x[2],y[2])
        assert mul(x,ident)==mul(ident,x)==x
        n+=1
    for k in K:
        if k[2]!=one: continue
        assert mul(k,k)==k
        for u in S:
            assert (mul(mul(k,u),k)==k)==(u[2]==one)
    # Distinct hard idempotents can have the same group coordinate.
    assert len({x for x in K if x[2]==one})==4
    # Dropping either literal sentinel can change the result, even at group 1.
    x=((0,0),(0,0),one); y=((1,1),(1,1),one)
    assert mul(x,y)!=x and mul(y,x)!=x and mul(mul(x,y),x)==x
    return n

def distances():
    count=0
    seen=set()
    for b in range(1,5):
        for gaps in product(range(10),repeat=3):
            starts=[0]
            for gap in gaps: starts.append(starts[-1]+b+gap)
            d0=min(y-x for x,y in zip(starts,starts[1:]))
            d=gcd(*starts)
            g=d0-b
            p=starts[1]-b
            q=starts[3]-(starts[2]+b)
            for L in range(p+1):
                for R in range(q+1):
                    # Inner seed at starts[1], and the later inner seed is
                    # included. Shift component boundaries independently.
                    P=p-L
                    Q=q-R
                    A=P if P<g else g+(P-g)%d
                    B=Q if Q<g else g+(Q-g)%d
                    inner_right=starts[2]-starts[1]+R
                    X=A+L; Y=B+inner_right
                    assert X>=g and Y>=g
                    assert (X-g)%d==(Y-g)%d==0
                    n=L+b+inner_right
                    code_value=X+Y-2*g+3*d0
                    assert code_value==n+A+B+b+d0
                    assert n<=code_value<=n+6*d0
                    seen.add((d<d0,g==0))
                    count+=1
    assert seen==set(product((False,True),repeat=2))
    # A gcd may fail to be a realized distance.
    sites=(0,14,35,55)
    ds={y-x for x,y in product(sites,repeat=2) if y>x}
    assert gcd(*ds)==1 and 1 not in ds
    return count

def macro_cuts():
    rng=Random(2026120801)
    n=0; many=0
    for _ in range(1800):
        N=rng.randrange(7,17)
        q=rng.randrange(1,5)
        T=rng.randrange(1,10)
        scheme=[None]+[((i-1,i-1) if rng.random()<0.6 else tuple(rng.randrange(i) for _ in range(2)))
                       for i in range(1,N)]
        ln=[1]
        for i in range(1,N):
            a,b=scheme[i]; ln.append(ln[a]+ln[b])
        def visit(i,p,lo):
            yield i,p,lo,lo+ln[i]
            if i:
                a,b=scheme[i]
                yield from visit(a,p+(0,),lo)
                yield from visit(b,p+(1,),lo+ln[a])
        tree={p:(i,lo,hi) for i,p,lo,hi in visit(N-1,(),0)}
        base=[]
        for p,(i,l,r) in tree.items():
            if ln[i]>T and max(ln[j] for j in scheme[i])<=T:
                base.append(p)
        c=defaultdict(int)
        for p in base:
            for j in range(len(p)+1): c[p[:j]]+=1
        macros=[p for p in tree if c[p]>=2*q+1 and max(c[p+(0,)],c[p+(1,)])<2*q+1]
        B=2*q*(N+2)*T+T
        by=defaultdict(list)
        for p in sorted(macros): by[tree[p][0]].append(p)
        for p in macros:
            _,l,r=tree[p]
            assert r-l<=2*B
            candidates=sorted(a for a in base if a[:len(p)]==p)
            for i in range(1,2*q,2):
                _,ll,rr=tree[candidates[i]]
                assert l<ll<rr<r
                if i+2<2*q:
                    assert tree[candidates[i+2]][1]-rr>=2
        marks={z for ps in by.values() for z in (ps[0],ps[-1])}
        paths={p[:i] for p in marks for i in range(len(p)+1)}
        off=[p for p in tree if p and p not in paths and p[:-1] in paths and p[:-1] not in marks]
        assert len(paths)<=2*N*N and len(off)<=2*N*N
        for p in off:
            _,l,r=tree[p]
            for z in macros:
                if z[:len(p)]!=p: continue
                y=tree[z][0]
                assert tree[by[y][0]][2]<=l<=r<=tree[by[y][-1]][1]
            n+=1
        if len(macros)>len(marks): many+=1
    assert many>=100 and n>=100
    return n,many

def selection_and_filler():
    rng=Random(7141212)
    total=0
    for _ in range(10000):
        d=rng.randrange(1,40)
        vals=[d*rng.randrange(1,60)]
        for i in range(rng.randrange(2,35)):
            vals.append(d*rng.randrange(1,8*vals[-1]//d+1))
        top=vals[-1]
        if top<=d: continue
        Vstar=d*rng.randrange(1,top//d+1)
        bound=rng.randrange(1,Vstar+1)
        picked=[]
        running=0
        for v in vals:
            if v<=running: continue
            if running+v>=bound: break
            picked.append(v)
            running+=v
        assert running<bound<=9**len(picked)*vals[0]
        target=Vstar-running
        assert 0<target<=top
        for v in reversed(vals):
            k,target=divmod(target,v)
            assert k<=7
        assert 0<=target<vals[0] and target%d==0
        total+=1
    return total

if __name__=='__main__':
    print("Rectangular S3 translation hull: %d homomorphism checks; singleton-sentinel failure controls."%translation_hull())
    print("Sentinel distances and value arithmetic: %d branch placements."%distances())
    print("Count and greedy filler: %d nonmonotone bounded-ratio paths."%selection_and_filler())
    a,b=macro_cuts()
    print("Macro-seed parse geometry: %d off-spine subtrees, %d parses with unmarked macro-seeds."%(a,b))
