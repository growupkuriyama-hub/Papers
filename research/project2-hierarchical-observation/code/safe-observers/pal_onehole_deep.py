"""EXPERIMENT ONLY: deeper one-hole search for selected pairs that had no
witness in pal_patterns.py. Looks for s,t with |s|,|t| <= 9 such that
s x t and s y t are both palindromes (this is exactly 'x and y share a
context after a common one-hole extension')."""
import itertools
ispal = lambda w: w == w[::-1]
def words(n): return [""] + ["".join(t) for k in range(1, n+1) for t in itertools.product("ab", repeat=k)]
W = words(9)
for x, y in [("ab", "baa"), ("a", "babb"), ("ab", "aabb"), ("ba", "aab")]:
    hit = None
    for s in W:
        for t in W:
            if ispal(s + x + t) and ispal(s + y + t): hit = (s, t); break
        if hit: break
    print(x, y, "witness:", hit)
