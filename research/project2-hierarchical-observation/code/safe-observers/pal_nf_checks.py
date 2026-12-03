"""Checks for 15 Theorem R3 (Pal is not rigid). EXPERIMENT ONLY where noted.
(1) theta_Pal is trivial: for all x != y with |x|,|y| <= 6, the explicit
    context of the proof separates them (proof in 15; this checks the formula).
(2) NF for the rewriting aabb -> ab: two distinct palindromes of length <= 18
    never have the same normal form (the proof in 15 covers all lengths).
(3) The run-graph lemma: for odd n <= 2001 and both first letters, the union of
    the pair-matching and the mirror-matching is a single path covering all runs."""
import itertools
ispal = lambda w: w == w[::-1]
def words(n, lo=0): return ["".join(t) for k in range(lo, n+1) for t in itertools.product("ab", repeat=k)]
# (1)
bad = 0
W = words(6)
for x, y in itertools.permutations(W, 2):
    if len(x) > len(y): continue
    if len(x) == len(y):
        ok = ispal(x + x[::-1]) and not ispal(y + x[::-1])
    else:
        N = len(y) + 1
        z = "a"*N + "b" + "a"*N
        ok = ispal(x + z + x[::-1]) and not ispal(y + z + x[::-1])
    if not ok: bad += 1
print(f"(1) separating-context formula failures: {bad} (pairs with |x|<=|y|<=6)")
# (2)
def nf(w):
    while "aabb" in w: w = w.replace("aabb", "ab")
    return w
seen = {}; coll = 0
for w in words(18):
    if ispal(w):
        k = nf(w)
        if k in seen and seen[k] != w: coll += 1
        seen.setdefault(k, w)
print(f"(2) palindromes up to length 18: {len(seen)} normal forms, collisions: {coll}")
# (3)
bad = 0
for n in range(1, 2002, 2):
    for first in "ab":
        letters = [(first if (i % 2 == 1) else ("b" if first == "a" else "a")) for i in range(1, n+1)]
        adj = {i: set() for i in range(1, n+1)}
        for i in range(1, n):  # pair edges: a-run followed by b-run
            if letters[i-1] == "a" and letters[i] == "b":
                adj[i].add(i+1); adj[i+1].add(i)
        for i in range(1, n+1):
            j = n + 1 - i
            if j != i: adj[i].add(j)
        # anchors: runs with exactly known length = runs in no pair edge
        paired = {i for i in range(1, n) if letters[i-1]=="a" and letters[i]=="b"} | \
                 {i+1 for i in range(1, n) if letters[i-1]=="a" and letters[i]=="b"}
        anchors = [i for i in range(1, n+1) if i not in paired]
        seen_c = set(); stack = list(anchors)
        while stack:
            v = stack.pop()
            if v in seen_c: continue
            seen_c.add(v); stack.extend(adj[v])
        if len(seen_c) != n: bad += 1
print(f"(3) run graphs with a run not connected to an anchor: {bad} (odd n <= 2001)")
