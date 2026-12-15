from itertools import product
from collections import deque

# Labelled finite semigroups. No quotient by isomorphism.
def semigroups(n):
    for f in product(range(n), repeat=n*n):
        def mul(a,b): return f[a*n+b]
        if all(mul(mul(a,b),c)==mul(a,mul(b,c)) for a,b,c in product(range(n),repeat=3)):
            yield f

def check(f,n):
    one=n
    def m(a,b):
        if a==one: return b
        if b==one: return a
        return f[a*n+b]
    E=[e for e in range(n) if m(e,e)==e]
    def rank(x): return len({m(a,x) for a in range(n+1)})
    unit_cases=0
    for e in E:
        local={m(m(e,a),e) for a in range(n)}
        for x in local:
            unit=any(m(x,y)==m(y,x)==e for y in local)
            assert unit==(rank(x)==rank(e)), (f,e,x)
            unit_cases+=1
    ideals=[]
    for mask in range(1,1<<n):
        J={i for i in range(n) if mask>>i&1}
        if all(m(a,b) in J and m(b,a) in J for a in J for b in range(n)):
            ideals.append(J)
    cases=0
    for J in ideals:
        states=[(p,mask) for p in range(n+1) for mask in range(1<<n)]
        adj={s:set() for s in states}
        for p,mask in states:
            B=[x for x in range(n) if mask>>x&1]
            for a in J:
                for b in range(n):
                    dest={m(p,b)}|{m(x,a) for x in B}|{m(x,b) for x in B}
                    adj[p,mask].add((m(p,a),sum(1<<x for x in dest)))
        starts={(p,0) for p in range(n+1)}
        seen=set(starts); dq=deque(starts)
        while dq:
            for t in adj[dq.popleft()]:
                if t not in seen: seen.add(t); dq.append(t)
        cycle=set()
        for s in seen:
            frontier=deque(adj[s]); reached=set(adj[s])
            while frontier and s not in reached:
                for t in adj[frontier.popleft()]:
                    if t not in reached: reached.add(t); frontier.append(t)
            if s in reached: cycle.add(s)
        downstream=set(cycle); dq=deque(cycle)
        while dq:
            for t in adj[dq.popleft()]:
                if t not in downstream: downstream.add(t); dq.append(t)
        for C in range(1<<n):
            def passes(v):return v<n and bool(C>>v&1)
            exposed=any(passes(m(m(p,e),q)) and not passes(m(m(p,k),q))
                        for e in J if e in E for k in E if m(e,k)==m(k,e)==k
                        for p in range(n+1) for q in range(n+1))
            infinite_bad=any(passes(m(p,q)) and all(not passes(m(x,q)) for x in range(n) if mask>>x&1)
                             for p,mask in downstream for q in range(n+1))
            assert exposed==infinite_bad, (f,J,C,exposed,infinite_bad)
            cases+=1
    return unit_cases,cases

if __name__=='__main__':
    for n in (1,2,3):
        tables=units=cases=0
        for f in semigroups(n):
            u,c=check(f,n);tables+=1;units+=u;cases+=c
        print(f'n={n}: associative_tables={tables}, T1_cases={units}, W4_ideal_test_cases={cases}; PASS',flush=True)
