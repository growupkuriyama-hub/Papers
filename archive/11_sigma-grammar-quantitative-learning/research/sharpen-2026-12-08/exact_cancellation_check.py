"""Finite regression for the (baseline, switched-values) automaton on RTGs."""
from itertools import product

def check(q, binary):
    # Both operands and all constants range over the full realized group.
    leaves = {(x, frozenset()): 0 for x in range(q)}
    leaves.update({(x, frozenset([y])): 1 for x,y in product(range(q), repeat=2)})
    P = set(leaves)
    rules = {}
    while True:
        for s,t in product(tuple(P), repeat=2):
            a,U=s
            b,V=t
            nonempty = {binary(i,j) for i,j in product(U, {b}|V)}
            nonempty |= {binary(i,j) for i,j in product({a}|U, V)}
            dst = binary(a,b),frozenset(nonempty)
            rules[s,t]=dst
        new=P|set(rules.values())
        if new==P:
            break
        P=new
    positive = {s for s in leaves if leaves[s]}
    while (new:= positive|{d for (s,t),d in rules.items() if s in positive or t in positive}) != positive:
        positive=new
    yes={s for s in P if s[0] not in s[1]}
    edges={s:set() for s in P}
    for (s,t),d in rules.items():
        edges[d].add((s,t in positive))
        edges[d].add((t,s in positive))
    def reachable(s):
        seen=set(s)
        todo=list(s)
        while todo:
            for v,_ in edges[todo.pop()]:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        return seen
    for u in reachable(yes):
        if any(p and u in reachable([v]) for v,p in edges[u]):
            return len(P),float("inf")
    M={s:leaves.get(s,-float("inf")) for s in P}
    for _ in range(len(P)-1):
        nxt=M.copy()
        for (s,t),d in rules.items():
            nxt[d]=max(nxt[d],M[s]+M[t])
        M=nxt
    return len(P),1+max(M[s] for s in yes)

for q in (2,3,4,5):
    states, kappa = check(q, lambda a,b:(a+b)%q)
    assert kappa==q
    print(f"Z{q} binary addition: states={states}, kappa={kappa}")
states,kappa=check(2,lambda a,b:a&b)
assert kappa==float("inf")
print(f"Boolean AND: states={states}, kappa={kappa}")
