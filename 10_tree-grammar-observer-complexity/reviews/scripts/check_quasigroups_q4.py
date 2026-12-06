import itertools
n=4
def partitions(s):
    if not s: yield []; return
    first,rest=s[0],s[1:]
    for p in partitions(rest):
        for i in range(len(p)):
            yield p[:i]+[[first]+p[i]]+p[i+1:]
        yield [[first]]+p
def is_cong(T,part):
    cls={}
    for i,b in enumerate(part):
        for x in b: cls[x]=i
    for x in range(n):
        for y in range(n):
            for x2 in range(n):
                if cls[x]!=cls[x2]: continue
                for y2 in range(n):
                    if cls[y]!=cls[y2]: continue
                    if cls[T[x][y]]!=cls[T[x2][y2]]: return False
    return True
parts=list(partitions(list(range(n))))
print("partitions",len(parts))
# Latin squares
rows=list(itertools.permutations(range(n)))
LS=[]
def rec(cur):
    if len(cur)==n: LS.append(tuple(cur)); return
    for r in rows:
        if all(r[j]!=c[j] for c in cur for j in range(n)): rec(cur+[r])
rec([])
print("latin squares",len(LS))
# abelian groups on {0..3}: Z4 and Z2^2 with all labelings
def groups():
    Gs=set()
    for perm in itertools.permutations(range(4)):
        z4=tuple(tuple(perm[(perm.index(a)+perm.index(b))%4] for b in range(4)) for a in range(4))
        v=tuple(tuple(perm[perm.index(a)^perm.index(b)] for b in range(4)) for a in range(4))
        Gs.add(z4);Gs.add(v)
    return Gs
Gs=groups()
def autos(G):
    res=[]
    for p in itertools.permutations(range(4)):
        if all(p[G[a][b]]==G[p[a]][p[b]] for a in range(4) for b in range(4)): res.append(p)
    return res
affine=set()
for G in Gs:
    A=autos(G)
    for phi in A:
        for psi in A:
            for c in range(4):
                T=tuple(tuple(G[G[phi[x]][psi[y]]][c] for y in range(4)) for x in range(4))
                affine.add(T)
affLS=[T for T in LS if T in affine]
print("affine latin squares",len(affLS))
simple=[T for T in LS if all(len(p) in (1,4) for p in parts if is_cong(T,p))]
print("simple",len(simple),"simple&nonaffine",sum(1 for T in simple if T not in affine))
# nonsimple ones: chain with affine factors? count nonsimple
ns=[T for T in LS if T not in simple]
print("nonsimple",len(ns), "nonsimple nonaffine", sum(1 for T in ns if T not in affine))
# Q4 example
Q4=((0,1,3,2),(1,2,0,3),(3,0,2,1),(2,3,1,0))
print("Q4 latin",Q4 in LS,"congs",[p for p in parts if is_cong(Q4,p)])
m=lambda x,y:Q4[x][y]
pi=lambda x,y,z,w:m(m(x,y),m(z,w))
print(pi(0,0,0,0),pi(0,1,0,3),pi(1,0,0,0),pi(1,1,0,3))
print("Q4 commutative",all(Q4[x][y]==Q4[y][x] for x in range(4) for y in range(4)), "affine?",Q4 in affine)
