"""Finite controls for the charging and mixed-bridge proofs, not proofs."""

from collections import Counter, defaultdict, deque
from itertools import product
from random import Random


def two_step(rules,i,x):
    return tuple(z for y in rules[i][x] for z in rules[i-1][y])


def charge(rules,i,p,q):
    p1=rules[i][p][0]
    q1=rules[i][q][-1]
    left=two_step(rules,i,p)
    left1=two_step(rules,i-1,p1)
    if left.count(left[0])!=1 or left1.count(left1[0])!=1:
        return 0
    if q1!=p1:
        right=two_step(rules,i-1,q1)
        assert right.count(right[-1])>=2
        return 1
    q2=rules[i-1][q1][-1]
    right=two_step(rules,i-2,q2)
    assert right.count(right[-1])>=2
    return 2


def width_two(rng):
    opts=list(product(tuple(product(range(2),repeat=2)),repeat=2))
    ctr=Counter()
    for top,middle,bottom in product(opts,repeat=3):
        # The tested window is i=4; the bottom rule finishes the right proof.
        rules=[None,opts[0],bottom,middle,top]
        for p,q in product(range(2),repeat=2):
            ctr[charge(rules,4,p,q)]+=1
    assert ctr[1] and ctr[2]
    counts=Counter()
    varied=0
    for run in range(10000):
        h,r=rng.randrange(4,81),rng.randrange(2,6)
        arity=[0]+[r if run%2==0 else rng.randrange(2,6) for _ in range(h)]
        varied+=len(set(arity[1:]))>1
        rules=[None]+[tuple(tuple(rng.randrange(2) for _ in range(arity[i]))
                             for _ in range(2)) for i in range(1,h+1)]
        if run%3==0:
            # Stress-test many consecutive left-bad steps.
            interval=rng.randrange(1,h)
            for i in range(1,h+1):
                r=arity[i]
                rules[i]=((0,)+(1,)*(r-1),(1,)*r if i%interval else (0,)*r)
        p=[0]*(h+1)
        q=[0]*(h+1)
        p[h]=q[h]=rng.randrange(2)
        for i in range(h,0,-1):
            p[i-1]=rules[i][p[i]][0]
            q[i-1]=rules[i][q[i]][-1]
        gl=gr=0
        n=[1]
        for r in arity[1:]:
            n.append(n[-1]*r)
        prev=[None]*3
        for i in range(2,h+1):
            l=two_step(rules,i,p[i])
            rr=two_step(rules,i,q[i])
            gl+=l.count(l[0])>=2
            gr+=rr.count(rr[-1])>=2
            if l.count(l[0])>=2:
                weight=l.index(l[0],1)*n[i-2]
                assert n[i-2]<=weight<n[i]
                if prev[i%3] is not None:
                    assert weight>2*prev[i%3]
                prev[i%3]=weight
            if i>=4:
                counts[charge(rules,i,p[i],q[i])]+=1
        assert h<=3+2*(gl+gr)
    print(f"width two: {sum(ctr.values())} exhaustive local windows, {ctr[1]} and {ctr[2]} "
          f"positive charges of each kind; 10000 full schedules ({varied} mixed radix), "
          f"{counts[1]+counts[2]} witnessed charges")


def three_phase_geometry():
    cases=0
    for k in range(2,24):
        h=k*k+k-1
        # 0=A, 1=B, 2=C
        rules=[None]+[((0,2),(2,1),(0,1) if i%(k+1)==0 else (2,2))
                      for i in range(1,h+1)]
        for depth in range(1,8):
            for side in [0,1]:
                returns=[None]+[[0]*3 for _ in range(h)]
                for i in range(1,h+1):
                    for x in range(3):
                        good=False
                        if i>=depth:
                            count=[int(z==x) for z in range(3)]
                            extreme=x
                            for j in range(i,i-depth,-1):
                                update=[0,0,0]
                                for p in range(3):
                                    for c in rules[j][p]:
                                        update[c]+=count[p]
                                count=update
                                extreme=rules[j][extreme][side]
                            good=count[extreme]>1
                        returns[i][x]=int(good)+(returns[i-1][rules[i][x][side]]
                                                 if i>1 else 0)
                        assert returns[i][x]<=k+1+(k-1)*depth
                cases+=1
    print(f"width-three extreme obstruction: {cases} depth/orientation band systems checked at every subroot")


def packed_bridges(rng):
    checked=gaps=0
    for _ in range(12000):
        h=rng.randrange(15,125)
        s=set()
        i=rng.randrange(2,5)
        while i<h:
            s.add(i)
            i+=rng.randrange(3,8)
        route=[]
        live=[]
        i=h
        while i>0:
            live.append(i)
            if i in s:
                route.append(('bridge',i-2,rng.randrange(8)))
                i-=2
            else:
                route.append(('code',i-1,rng.randrange(8)))
                i-=1
        fst={}
        for kind,j,t in reversed(route):
            if kind=='bridge':
                fst.setdefault(t,j)
        assert all(j+3 in live and (j+3) not in s for j in fst.values())
        removed={j+d for j in fst.values() for d in [0,1]}
        slots=defaultdict(list)
        for kind,j,t in route:
            if kind=='code' and j not in removed:
                slots[sum(z<j for z in removed),t].append(j)
        if not slots:
            continue
        chosen=max(slots.values(),key=len)
        lo,hi=min(chosen),max(chosen)
        for kind,j,t in route:
            if kind=='bridge' and lo<j<hi:
                assert fst[t]+2<=lo
                assert all((2**i-2**lo)%(2**(fst[t]+2))==0 for i in chosen)
                gaps+=1
        checked+=1
    # If switches are only two apart, the chosen route skips the needed parent.
    i=8
    live=[]
    while i>0:
        live.append(i)
        i-=2 if i in (7,5) else 1
    assert 5 in live and 6 not in live
    print(f"mixed bridge inventory: {checked} selected zones, {gaps} interior bridge divisibilities; "
          "switch spacing control checked")


if __name__=='__main__':
    rng=Random(20261208)
    width_two(rng)
    three_phase_geometry()
    packed_bridges(rng)
