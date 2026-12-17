"""Finite audit of labelled subdivisions and the reset-requiring W_n grammar."""
from collections import defaultdict, deque
from itertools import product


def graph(n):
    initial = (("X", n),)
    queue = deque([initial])
    out = {initial: {}}
    while queue:
        s = queue.popleft()
        if not s:
            continue
        (letter, i), *tail = s
        tail = tuple(tail)
        if letter != "X":
            moves = {letter: tail}
        elif i == 0:
            moves = {"u": tail}
        else:
            moves = {"b": (("X", i-1), ("X", i-1), ("b", i)) + tail,
                     "c": (("X", i-1), ("c", i)) + tail}
        out[s] = moves
        for t in moves.values():
            if t not in out:
                out[t] = {}
                queue.append(t)
    return out


def subdivide(old, counts, extra_u=0, cut=0, marker=0):
    old = {s: dict(edges) for s, edges in old.items()}
    v = ()
    for i in range(extra_u):
        old[v]["u"] = nxt = ("tail", i)
        old[nxt] = {}
        v = nxt
    new = {s: {} for s in old}
    for s, edges in old.items():
        for a,t in edges.items():
            m = counts[a]
            take = m-cut if t == v and cut else m
            assert take >= 1
            p = s
            for i in range(1, take+1):
                q = t if i == m else ("phase", s, a, i)
                new[p][a,i] = q
                new.setdefault(q,{})
                p = q
            if t == v and cut:
                del new[v]
                v = p
    for j in range(marker):
        q = ("marker", j)
        new[v]["#",j] = q
        new[q] = {}
        v = q
    return new


def audit(g):
    indeg = defaultdict(set)
    for s, ms in g.items():
        for a,t in ms.items():
            assert a not in indeg[t]
            indeg[t].add(a)
    by_ends = defaultdict(list)
    by_word = defaultdict(dict)
    for p in g:
        q = deque([(p, (), frozenset())])
        while q:
            t, w, prefix = q.popleft()
            assert t not in prefix, "cycle"
            by_word[w][p] = t
            by_ends[p,t].append(w)
            q.extend((s,w+(a,),prefix|{t}) for a,s in g[t].items())
    for paths in by_ends.values():
        if len(paths)>1:
            assert min(map(len,paths))>1, "one-edge alternative"
            assert all(by_word[w] == by_word[paths[0]] for w in paths)
    return len(g),len(by_word),sum(map(len,by_ends.values()))


def words(n, required=False):
    if n == 0:
        return set() if required else {"u"}
    prev = words(n-1)
    result = {"c"+w+"c" for w in prev}
    if not required:
        return result | {"b"+v+w+"b" for v,w in product(prev,repeat=2)}
    req = words(n-1,True)
    return result | {"b"+v+w+"b" for v,w in product(req,prev)} | {
        "b"+v+w+"b" for v,w in product(prev,req)}


for i in range(4):
    g = graph(i)
    for opt,sub in [
        ("logical",g),
        ("unequal subdivisions",subdivide(g,{"u":2,"b":3,"c":1})),
        ("fresh marker",subdivide(g,{"u":1,"b":2,"c":3},marker=3)),
        ("repeated u, truncated",subdivide(g,{"u":3,"b":2,"c":1},extra_u=2,cut=2)),
    ]:
        print(i,opt,"states, factors, occurrences:",*audit(sub))
for i in range(1,5):
    ordinary,required = words(i),words(i,True)
    free = ordinary-required
    assert required == {w for w in ordinary if "c" in w}
    assert len(free) == 1
    (w,) = free
    assert len(w) == 3*2**i-2
    print(i,"word count:",len(ordinary),"required:",len(required),"free length:",len(w))
