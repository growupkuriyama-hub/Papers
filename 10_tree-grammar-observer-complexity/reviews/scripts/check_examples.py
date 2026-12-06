# least sizes per (nonterminal,value) via fixpoint
def least(rules, ops, nts):
    INF=10**18; d={}
    changed=True
    while changed:
        changed=False
        for A,(sym,ch) in rules:
            if not ch:
                v=ops[sym](); key=(A,v)
                if d.get(key,INF)>1: d[key]=1; changed=True
            else:
                import itertools
                opts=[[(v,s) for (B,v),s in d.items() if B==c] for c in ch]
                for combo in itertools.product(*opts):
                    v=ops[sym](*[x[0] for x in combo]); s=1+sum(x[1] for x in combo)
                    if d.get((A,v),INF)>s: d[(A,v)]=s; changed=True
    return d
for name,f in [("AND",lambda x,y:x&y),("XOR",lambda x,y:x^y)]:
    for n in range(1,6):
        rules=[(0,('a',())),(0,('b',()))]
        for i in range(1,n+1): rules+= [(i,('a',())),(i,('f',(i-1,i-1)))]
        d=least(rules,{'a':lambda:0,'b':lambda:1,'f':f},None)
        tau=max(d.values()); print(name,n,tau, 2**(n+1)-1 if name=="AND" else 2*n+1)
# concrete pair M_n with AND: states X_i, Y_i, Xa
for n in range(1,6):
    rules=[('X0',('b',())),('Xa',('a',()))]
    for i in range(1,n+1):
        rules+=[(f'X{i}',('f',(f'X{i-1}','Xa'))),(f'Y{i}',('f',(f'X{i-1}',f'X{i-1}'))),(f'X{i}',('f',(f'Y{i}','X0')))]
    d=least(rules,{'a':lambda:0,'b':lambda:1,'f':lambda x,y:x&y},None)
    theta=max(min(s for (B,v),s in d.items() if B==A) for A in set(r[0] for r in rules))
    print("M",n,"tau1@Xn",d.get((f'X{n}',1)),2**(n+2)-3,"theta",theta,4*n-1)
# f2 comb
f2=[[0,1,2],[1,0,1],[2,1,0]]
import itertools
for k in range(1,7):
    ok=True
    for U in itertools.product([0,1],repeat=k):
        v=2
        for x in reversed(U): v=f2[x][v]
        if any(U) and v==2: ok=False
    print("comb",k,"fully sensitive",ok)
# prop tight
for m in range(1,5):
  for q in range(2,6):
    from math import gcd
    if gcd(m,q)!=1: continue
    rules=[(0,('a',()))]+[(i,('g',((i+1)%m,))) for i in range(m)]
    d=least(rules,{'a':lambda:0,'g':lambda p:(p+1)%q},None)
    theta=max(min(s for (B,v),s in d.items() if B==A) for A in range(m))
    assert (theta,len(d),max(d.values()))==(m,m*q,m*q),(m,q)
print("tight ok")
