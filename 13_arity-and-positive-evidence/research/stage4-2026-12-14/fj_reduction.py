"""Check the NL-hardness route of Proposition 9.2 via Fleischer-Jack, Lemma 4.9.

For random DFAs (q0 not final) build the transducer output of
[Fleischer-Jack 2020, Lemma 4.9] and add a second letter b' equal to b.
Then: empty language -> every square is the zero, so the
only idempotent is minimal and (F) holds vacuously; nonempty language ->
the words u b and u b' act as one idempotent with a larger image than the
zero (hence transient), and they do not commute as words.
"""
import random
from itertools import product

def build(n, k, delta, q0, F):
    states = [None] + [(q, c) for q in range(n) for c in range(1, n + 1)]
    idx = {s: i for i, s in enumerate(states)}
    letters = {}
    for a in range(k):
        for j in range(1, n + 1):
            t = []
            for s in states:
                if s is None: t.append(0); continue
                q, c = s
                t.append(idx[(delta[q][a], c + 1)] if (c == j and c < n and q not in F) else 0)
            letters[("a", a, j)] = tuple(t)
    tb = tuple(0 if s is None else (idx[(q0, 1)] if s[0] in F else 0) for s in states)
    letters["b"] = tb
    letters["b'"] = tb
    return states, letters

def mul(x, y):  # apply x then y
    return tuple(y[i] for i in x)

def closure(gens):
    S = set(gens)
    frontier = list(S)
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                z = mul(x, g)
                if z not in S:
                    S.add(z); new.append(z)
        frontier = new
    return S

def accepts_word(n, k, delta, q0, F):
    """A shortest accepted word; its proper prefixes avoid F."""
    seen, frontier = {q0: None}, [q0]
    while frontier:
        nxt = []
        for q in frontier:
            for a in range(k):
                r = delta[q][a]
                if r in seen: continue
                seen[r] = (q, a); nxt.append(r)
                if r in F:
                    path, x = [], r
                    while seen[x] is not None:
                        p, b = seen[x]; path.append(b); x = p
                    return path[::-1]
        frontier = nxt
    return None

random.seed(1)
counts = {"empty": 0, "nonempty": 0}
for trial in range(300):
    n, k = random.randint(2, 4), random.randint(1, 2)
    delta = [[random.randrange(n) for _ in range(k)] for _ in range(n)]
    q0 = 0
    F = {q for q in range(1, n) if random.random() < 0.3}
    states, L = build(n, k, delta, q0, F)
    zero = tuple(0 for _ in states)
    gens = list(set(L.values()))
    S = closure(gens)
    idem = [e for e in S if mul(e, e) == e]
    minsize = min(len(set(e)) for e in S)
    w = accepts_word(n, k, delta, q0, F)
    if w is None:
        assert all(mul(x, x) == zero for x in S)
        assert idem == [zero] and len(set(zero)) == minsize
        counts["empty"] += 1
    else:
        assert 1 <= len(w) <= n - 1
        u = [("a", a, j + 1) for j, a in enumerate(w)]
        def act(word):
            t = tuple(range(len(states)))
            for x in word: t = mul(t, L[x])
            return t
        v1, v2 = act(u + ["b"]), act(u + ["b'"])
        assert v1 == v2 and mul(v1, v1) == v1
        assert len(set(v1)) > minsize          # transient (Lemma 3.1)
        x, y = u + ["b"], u + ["b'"]
        assert x + y != y + x                  # the two words do not commute
        counts["nonempty"] += 1
print("Fleischer-Jack route checked", counts)
