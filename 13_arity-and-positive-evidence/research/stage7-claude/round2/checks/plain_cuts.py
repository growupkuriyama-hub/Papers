"""Finite check (not a proof): with the trivial typing, a singleton {w}
can satisfy Sub_2 while containing z X z for a 'plain-cut' key z = P U Q.
Then z X z and z_2 X z_0 = P U U Q X P Q are not equivalent for Sub_2,
so a move licensed by a single occurrence of z needs the letter of
Theorem th:test (positive gap a inside the key)."""
from collections import defaultdict
from itertools import product

def sub2_singleton(w):
    n = len(w)
    D = defaultdict(set)          # tuple -> set of contexts
    for i in range(n):
        for j in range(i+1, n+1):
            for k in range(j+1, n+1):       # gap w[j:k] nonempty
                for l in range(k+1, n+1):
                    D[(w[i:j], w[k:l])].add((w[:i], w[j:k], w[l:]))
    byctx = defaultdict(set)
    for x, cs in D.items():
        for c in cs:
            byctx[c].add(x)
    for c, xs in byctx.items():
        xs = list(xs)
        for a in xs[1:]:
            if D[a] != D[xs[0]]:
                return False
    return True

found = []
for P, U, Q in [("a","b","c"), ("ab","c","d"), ("a","bc","d")]:
    for X in ["", "e", "ee", "a", "c"]:
        z = P+U+Q
        w = z+X+z
        ok = sub2_singleton(w)
        found.append((P, U, Q, X, w, ok))
        print(P, U, Q, repr(X), w, "Sub2:", ok,
              "| z_2 X z_0 =", P+U+U+Q+X+P+Q, "in L:", False)
assert any(r[-1] for r in found)

# Contrast: with the letter of th:test (z = P a T' a Q) a single occurrence
# already forces two equal-type 2-tuples into one context, so a singleton
# {z X z} with distinct move outcomes cannot satisfy Sub_2.
for P, Tp, Q, X in [("p","","q","e"), ("p","b","q","e"), ("p","b","q","")]:
    z = P+"a"+Tp+"a"+Q
    w = z+X+z
    print("letter key", z, repr(X), w, "Sub2:", sub2_singleton(w))
    assert not sub2_singleton(w)
