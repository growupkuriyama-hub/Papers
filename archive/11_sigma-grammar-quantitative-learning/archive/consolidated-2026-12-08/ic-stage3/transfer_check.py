"""Finite regressions for the exact Stage 3 padding interface."""
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import random
import sys

A, B, P, Q = (("a",), ("b",), ("p",), ("q",))
HOLE = ("_",)

def addresses(t):
    yield (), t
    for i, c in enumerate(t[1:]):
        for pos, sub in addresses(c):
            yield (i,) + pos, sub

def cut(t, pos):
    if not pos:
        return HOLE
    i, *tail = pos
    return (*t[:i+1], cut(t[i+1], tail), *t[i+2:])

def evaluation(t, ops, plug=0):
    if t == HOLE:
        return plug
    return ops[t[0]](*(evaluation(c, ops, plug) for c in t[1:]))

def typ(t, ops):
    return tuple(evaluation(t, ops, v) for v in (0,1))

def distributions(L):
    d0, d1 = defaultdict(set), defaultdict(set)
    for t in L:
        for p, s in addresses(t):
            k = cut(t,p)
            d0[s].add(k)
            for q, u in addresses(s):
                d1[cut(s,q)].add((k,u))
    return d0,d1

def good(d, ops):
    dct = {}
    for z, envs in d.items():
        for env in envs:
            q = (typ(z,ops),env)
            v = dct.setdefault(q,z)
            if d[v] != envs:
                return False
    return True

def pad_i(pads,ops):
    D = [distributions([P])[1] for P in pads]
    all_factors = set().union(*(set(d) for d in D)) - {HOLE}
    for p,q in combinations(all_factors,2):
        if typ(p,ops)==typ(q,ops):
            ps=[d.get(p,set()) for d in D]
            qs=[d.get(q,set()) for d in D]
            if any(x&y for x,y in zip(ps,qs)) and ps!=qs:
                return False
    return True

def pad_g(d, pads, ops):
    names = {s for p in pads for _,s in addresses(p) if len(s)==1}
    return all(
        not (d[a]&d[b])
        for a in names if a in d
        for b in d if a!=b and typ(a,ops)==typ(b,ops)
    )

def roles(z, act):
    if z==HOLE:
        return "identity"
    if z[0] not in act:
        return "interior"
    while z!=HOLE:
        i, = [i for i,c in enumerate(z[1:]) if any(t==HOLE for _,t in addresses(c))]
        if i not in act[z[0]]:
            return "cross"
        z=z[i+1]
    return "pure"

def pad_x(d,act,ops):
    shared={}
    for z, envs in d.items():
        if roles(z,act)=="cross":
            for env in envs:
                shared[(typ(z,ops),env)] = z
    for z, envs in d.items():
        if roles(z,act)=="pure" and len({t for k,t in envs})>1:
            if any((typ(z,ops),env) in shared for env in envs):
                return False
    return True

def pad(t,p):
    if len(t)==1:
        return t
    return ("F",pad(t[1],p),pad(t[2],p),p)

def local_regressions():
    ident=lambda x:x
    proj=lambda x,y:y
    ops={"a":lambda:1,"b":lambda:0,"p":lambda:1,"q":lambda:1,
         "f":proj,"F":lambda x,y,z:y,"J":lambda x,y:x&y,
         "U":ident,"V":lambda x,y,z:x,"e":lambda:1,"g":ident}
    # Rank-one-only loss despite protected reused ground leaf.
    l={("f",A,B),("f",B,B)}
    d0,d1=distributions(l)
    new=distributions({pad(t,A) for t in l})
    assert good(d0,ops) and good(d1,ops) and pad_g(d0,[A],ops)
    assert good(new[0],ops) and not good(new[1],ops)
    assert not pad_x(new[1],{"F":(0,1)},ops)
    print("protected repeated leaf: sort 0 PASS; mixed rank-one obstruction detected")

    # Fresh nonleaf padding; singletons pass but simultaneous I fails.
    p1,p2=("J",P,P),("J",P,Q)
    assert pad_i([p1],ops) and pad_i([p2],ops) and not pad_i([p1,p2],ops)
    d0,d1=distributions({("V",("e",),p1,p2)})
    assert good(d0,ops) and not good(d1,ops)
    print("fresh nonleaf pads: each singleton PASS; simultaneous rank-one obstruction detected")

    # Repeated leaf under a fresh unary padding guard, both conditions hold.
    l={("f",A,A)}; padtree=("U",A)
    d0,d1=distributions(l)
    new=distributions({pad(t,padtree) for t in l})
    assert good(d0,ops) and good(d1,ops) and pad_g(d0,[padtree],ops)
    assert pad_i([padtree],ops) and pad_x(new[1],{"F":(0,1)},ops)
    assert all(good(d,ops) for d in new)
    print("repeated leaf in fresh unary nonleaf pad: transfer PASS")

def fill(z,t):
    if z==HOLE:
        return t
    return (z[0],*(fill(c,t) for c in z[1:]))

def implication_regression():
    a=("a",)
    p=[a]
    for i in range(8):
        p.append(("f",p[-1],p[-1]))
    d=("f",p[8],a)
    codes={"u":((1,p[5]),(1,p[3])),
           "b":((1,p[6]),(1,p[2])), "c":((0,p[4]),)}
    def encoded(w,anchor):
        ans=anchor
        for d,s in reversed([q for v in w for q in codes[v]]):
            ans=("f",ans,s) if d==0 else ("f",s,ans)
        return ans
    def ph(t):
        if t==HOLE:
            return t
        return pad(t,a)
    formal=("f",HOLE,a)
    W=("F",a,a,HOLE)
    Z=ph(formal)
    ops={"a":lambda:0,"f":lambda x,y:1-x|y,"F":lambda x,y,z:(1-x|y)&(1-z)}
    assert typ(W,ops)==typ(Z,ops)==(1,0)
    L={ph(encoded(w,d)) for w in ("buub","cuc")}
    t=next(iter(L))
    P1=ph(p[1]); P8=ph(p[8]); D=ph(d)
    k=cut(t,next(pos for pos,u in addresses(t) if u==P1))
    k2=cut(t,next(pos for pos,u in addresses(t) if u==D))
    assert fill(k,fill(Z,a))==fill(k,fill(W,a))==t
    assert fill(k2,fill(Z,P8))==t and fill(k2,fill(W,P8)) not in L
    print("actual ternary implication minor: baseline rank-one obstruction confirmed at n=1")

def implication_anchor_regression():
    def checker():
        candidates = [
            Path("../../native-coding-reproduction").resolve(),
            Path("repo/11_sigma-grammar-quantitative-learning/research/native-coding-reproduction").resolve(),
        ]
        sys.path.insert(0,str(next(x for x in candidates if (x/"tree_subst.py").exists())))
        from tree_subst import Checker
        return Checker
    Checker=checker()
    a,b=("a",),("b",)
    p=[a]
    for i in range(8):
        p.append(("f",p[-1],p[-1]))
    c={"u":((1,p[5]),(1,p[3])),
       "b":((1,p[6]),(1,p[2])), "c":((0,p[4]),), "m":((1,p[8]),)}
    def words(n):
        if n==0:
            return ["u"]
        w=words(n-1)
        return ["b"+x+y+"b" for x in w for y in w]+["c"+x+"c" for x in w]
    def encode(w):
        t=b
        for d,s in reversed([q for v in w+"m" for q in c[v]]):
            t=("f",t,s) if d==0 else ("f",s,t)
        return pad(t,a)
    ops={"a":lambda:0,"b":lambda:0,"F":lambda x,y,z:((1-x)|y)&(1-z)}
    for n in (1,2):
        data=[(w,encode(w)) for w in words(n)]
        assert all(evaluation(t,ops)==("c" in w) for w,t in data)
        for mode in (0,1):
            L=[t for w,t in data if mode==0 or "c" in w]
            res=Checker(ops,(0,1)).run(L)
            assert all(q[2]==0 for q in res[:2]), (n,mode,res[:2])
            print(f"actual ternary implication minor, fresh anchor: n={n} filter={mode} {[(q[0],q[1]) for q in res[:2]]} PASS")

def random_regression():
    rng=random.Random(20261207)
    tops=[A,B] + [("f",a,b) for a,b in product((A,B),repeat=2)]
    tops += [("f",a,b) for a,b in product(tops,tops) if rng.randrange(4)==0]
    pads=(A,B,P,Q,("U",A),("U",P),("J",A,B),("J",P,Q),
          ("J",P,("J",P,P)),("J",("U",A),("U",B)))
    used=pass0=pass1=0
    for _ in range(1200):
        ftab=tuple(rng.randrange(2) for _ in range(4))
        f=lambda x,y:ftab[2*x+y]
        pt=rng.choice(pads)
        values={s:v for s,v in zip(("a","b","p","q"),rng.choices((0,1),k=4))}
        ops={s:(lambda v=v:v) for s,v in values.items()}
        ops.update(f=f,J=lambda x,y:x&y,U=lambda x:1-x)
        # Any F with the specified minor, varied independently on the other slot value.
        pval=evaluation(pt,ops)
        perturb=rng.randrange(2)
        ops["F"]=lambda x,y,z:f(x,y) if z==pval else f(x,y)^perturb
        l=set(rng.sample(tops,rng.randint(1,4)))
        if all(len(t)==1 for t in l):
            continue
        d0,d1=distributions(l)
        if not good(d0,ops) or not good(d1,ops):
            continue
        used+=1
        new0,new1=distributions({pad(t,pt) for t in l})
        g=pad_g(d0,[pt],ops)
        i=pad_i([pt],ops)
        x=pad_x(new1,{"F":(0,1)},ops)
        assert good(new0,ops)==g, (l,pt,ftab,g)
        assert (good(new0,ops) and good(new1,ops))==(g and i and x), (l,pt,ftab,g,i,x)
        pass0+=int(g)
        pass1+=int(g and i and x)
    print(f"random small cases: {used} source PASS; {pass0} ground transfer PASS; {pass1} both sorts PASS")
    print("predicted vs exhaustive direct substitution: all agree")

if __name__=="__main__":
    local_regressions()
    implication_regression()
    implication_anchor_regression()
    random_regression()
