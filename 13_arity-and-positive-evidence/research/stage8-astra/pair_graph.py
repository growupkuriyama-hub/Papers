"""One-hole failure for a complete DFA. Rows are states, columns are letters.

python pair_graph.py < example.json
Only the decision and retained graph are computed. No transition monoid.
"""
from collections import deque
import json, sys

def reverse(adj):
    rev=[[] for _ in adj]
    for v,row in enumerate(adj):
        for w in row:
            rev[w].append(v)
    return rev

def reach(adj,seeds):
    seen=set(seeds)
    todo=deque(seen)
    while todo:
        for w in adj[todo.popleft()]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return seen

def components(adj):
    # Iterative Kosaraju. Stack frames remember the next edge.
    seen=set()
    order=[]
    for v in range(len(adj)):
        if v in seen:
            continue
        stack=[(v,iter(adj[v]))]
        seen.add(v)
        while stack:
            u,edges=stack[-1]
            for w in edges:
                if w not in seen:
                    stack.append((w,iter(adj[w])))
                    seen.add(w)
                    break
            else:
                order.append(u)
                stack.pop()
    rev=reverse(adj)
    comp=[-1]*len(adj)
    for v in reversed(order):
        if comp[v]>=0:
            continue
        todo=[v]
        comp[v]=v
        while todo:
            for w in rev[todo.pop()]:
                if comp[w]<0:
                    comp[w]=v
                    todo.append(w)
    return comp

def classify(rows,final,start=0):
    n=len(rows)
    final=set(final)
    if not n or not rows[0] or start not in range(n) or not final.issubset(range(n)):
        raise ValueError('nonempty DFA with valid start and final states required')
    if any(len(r)!=len(rows[0]) or any(w not in range(n) for w in r) for r in rows):
        raise ValueError('one successor per letter required in every row')
    base=components(rows)
    access=reach(rows,[start])
    pairs=[[x*n+y for x,y in zip(a,b)] for a in rows for b in rows]
    sep=reach(reverse(pairs),(p*n+q for p in final for q in range(n) if q not in final))
    filt=[[w for w in row if base[w%n]==base[v%n]] for v,row in enumerate(pairs)]
    reset=reach(reverse(filt),(i*n+i for i in range(n)))
    comp=components(pairs)
    good={comp[v] for v in sep & reset if v//n in access}
    paths={v:{a:w for a,w in enumerate(row) if comp[w]==comp[v]}
           for v,row in enumerate(pairs) if comp[v] in good}
    return {'failure':any(len(r)>1 for r in paths.values()),'paths':paths}

if __name__=='__main__':
    print(json.dumps(classify(**json.load(sys.stdin)),sort_keys=True))
