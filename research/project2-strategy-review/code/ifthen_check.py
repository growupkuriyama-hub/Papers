"""Check the conflict family for the if-then language S -> a S c S | p
(a = 'if', c = 'then', p = atomic clause), and its depth-bounded truncation.
x_i = (pc)^i a^i. Claim: for i<j, x_i and x_j share the context
(a^j, (pc)^j p) and are separated by (a^i, (pc)^i p)."""
from functools import lru_cache
import sys

def member(w, maxdepth=None):
    # recursive-descent with memo: S -> a S c S | p ; depth counts nested a's
    sys.setrecursionlimit(100000)
    @lru_cache(maxsize=None)
    def S(i, d):  # set of end positions
        res = set()
        if i < len(w) and w[i] == 'p':
            res.add(i + 1)
        if i < len(w) and w[i] == 'a' and (maxdepth is None or d + 1 <= maxdepth):
            for j in S(i + 1, d + 1):
                if j < len(w) and w[j] == 'c':
                    res |= S(j + 1, d)
        return frozenset(res)
    return len(w) in S(0, 0)

def x(i): return "pc" * i + "a" * i
ok = True
for maxdepth in (None, 6):
    top = 6
    for i in range(1, top + 1):
        for j in range(i + 1, top + 1):
            common = "a" * j + x(i) + "pc" * j + "p", "a" * j + x(j) + "pc" * j + "p"
            sep = "a" * i + x(i) + "pc" * i + "p", "a" * i + x(j) + "pc" * i + "p"
            r = (member(common[0], maxdepth), member(common[1], maxdepth),
                 member(sep[0], maxdepth), member(sep[1], maxdepth))
            if r != (True, True, True, False):
                ok = False
                print("FAIL", maxdepth, i, j, r)
print("all checks passed" if ok else "some checks failed",
      "(full language, i<j<=6; depth<=6 truncation, i<j<=6)")
