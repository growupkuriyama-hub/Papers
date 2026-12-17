from itertools import combinations, product
A=range(6) # C0,C1,L0,L1,R0,R1
def f(x,y):
    tx,ty=int(x>=2),int(y>=2)
    bit=(x%2)^(y%2)^(int(x>=4)*ty)
    return bit if tx!=ty else 2+2*tx+bit
def comp(f,g): return tuple(f[x] for x in g)
table=tuple(f(i,j) for i,j in product(A,repeat=2))
S={table[i*6:(i+1)*6] for i in A}|{table[i::6] for i in A}
while 1:
    T=S|{comp(x,y) for x,y in product(S,repeat=2)}
    if T==S: break
    S=T
assert {len(set(s)) for s in S}=={4}
for e in S:
    if comp(e,e)!=e: continue
    H={comp(e,comp(s,e)) for s in S}
    assert all(any(comp(x,y)==comp(y,x)==e for y in H) for x in H)
profiles=[tuple(s[x] for s in sorted(S)) for x in A]
assert len(set(profiles))==6
I={tuple(sorted(set(s))) for s in S}
assert I=={(0,1,2,3),(0,1,4,5)}
assert set(table[:6])!=set(table[2*6:3*6])
print("six states: translations",len(S),"ranks",[4],"images",sorted(I),"intersection rank",2)
print("operation",''.join(map(str,table)))
for q,d in [(5,3),(6,3),(6,4)]:
    images=list(map(set,combinations(range(q),d)))
    candidates=[]
    for mask in range(1,1<<len(images)):
        if mask.bit_count()<3: continue
        F=[images[i] for i in range(len(images)) if mask>>i&1]
        if any(len(x&y)>d-2 for x,y in combinations(F,2)): continue
        # Every kernel may be labelled by d colours. Require all F images rainbow.
        cs=[c for c in product(range(d),repeat=q) if all(len({c[i] for i in x})==d for x in F)]
        if len({tuple(c[x] for c in cs) for x in range(q)})!=q: continue
        candidates.append(F)
    assert not candidates
    print("carrier",q,"rank",d,"separating families of >=3 images",len(candidates))
