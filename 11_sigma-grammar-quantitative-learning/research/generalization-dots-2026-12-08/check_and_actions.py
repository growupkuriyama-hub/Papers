"""Finite partial-action check for the one-leaf same-root AND/OR bridge."""
from collections import defaultdict, deque
from itertools import product
from math import ceil, log2

def model(table, slots, pad, n):
    def val(bits):
        i = bits[0]*4 + bits[1]*2 + bits[2]
        return (table >> i) & 1
    def positions(p, q):
        i, j = slots
        a = list(pad)
        a[i], a[j] = p,q
        return tuple(a)
    semantic = [val(positions(i, j)) for i, j in product((0,1), repeat=2)]
    assert semantic in ([0,0,0,1], [0,1,1,1])
    op_or = semantic == [0,1,1,1]
    good, bad = (0,1) if op_or else (1,0)
    H = 1 + ceil(log2(n))
    E = lambda h,r: ("E",h,r)
    C = lambda j: ("C",j)
    A,B,T = ("A",),("B",),("T",)
    rep = {0:A,1:B}
    rules = {}
    def add(args, out):
        assert args not in rules or rules[args] == out
        rules[args] = out
    add((A,)*3,B)
    actual_pad = tuple(rep[x] for x in pad)
    def place(p, q):
        i, j = slots
        a = list(actual_pad)
        a[i], a[j] = p,q
        return tuple(a)
    def atom(v):
        return E(0, int(v == bad))
    add(place(A,A),atom(0))
    add(place(B,B),atom(1))
    remaining = [i for i in range(3) if i not in slots]
    if sum(pad[i] for i in remaining) == 1:
        for i in range(3):
            args = tuple(int(k == i) for k in range(3))
            if val(args) == 0:
                add(tuple(rep[x] for x in args),atom(0))
    for h in range(H-1):
        for r,s in product(range(2**h+1), repeat=2):
            add(place(E(h,r),E(h,s)),E(h+1,r+s))
    add(place(E(H-1,0),E(H-1,0)),T)
    for i in range(1,n+1):
        add(place(E(H-1,i),E(H-1,i)),C(i-1))
    add(place(T,T),C(0))
    for i in range(n):
        add(place(C(i),C(i)),C(i+1))
    types = defaultdict(set, {A:{0}})
    while True:
        before = sum(map(len,types.values()))
        for args,out in rules.items():
            types[out].update(val(xs) for xs in product(*(types[a] for a in args)))
        if sum(map(len,types.values())) == before:
            break
    states = list(types)
    frame = defaultdict(dict)
    for args,out in rules.items():
        for i in range(3):
            fr = (i,args[:i]+args[i+1:])
            assert args[i] not in frame[fr] or frame[fr][args[i]] == out
            frame[fr][args[i]] = out
    actions = set()
    for (i, fixed), d in frame.items():
        assert len(set(d.values()))==len(d)
        for ts in product(*(types[st] for st in fixed)):
            obs = tuple(val(ts[:i]+(v,)+ts[i:]) for v in (0,1))
            actions.add((obs,frozenset(d.items())))
    seen = {((0,1),frozenset((s,s) for s in states))}
    q = deque(seen)
    endpoints = {}
    while q:
        obs,d2 = q.popleft()
        for x,y in d2:
            key = obs,x,y
            assert endpoints.get(key,d2)==d2, (table,slots,pad,n,key)
            endpoints[key]=d2
        for o1,d1 in actions:
            d1 = dict(d1)
            new = (tuple(o1[v] for v in obs),
                   frozenset((x,d1[y]) for x,y in d2 if y in d1))
            if new[1] and new not in seen:
                seen.add(new)
                q.append(new)
    assert types[C(n)] == {good,bad}

def main():
    count = 0
    for table in range(1,256,2):  # all-A input has value 1.
        for rest in range(3):
            slots = tuple(i for i in range(3) if i != rest)
            pad = tuple(int(i==rest) for i in range(3))
            ovs=[]
            for x,y in product((0,1),repeat=2):
                a=list(pad)
                a[slots[0]],a[slots[1]]=x,y
                i=a[0]*4+a[1]*2+a[2]
                ovs.append((table >> i) & 1)
            if ovs in ([0,0,0,1],[0,1,1,1]):
                for n in (1,2,3):
                    model(table,slots,pad,n)
                    count+=1
    print(f"same-root ternary AND/OR (one leaf), n=1..3: {count} complete finite partial-action checks")

if __name__ == "__main__":
    main()
