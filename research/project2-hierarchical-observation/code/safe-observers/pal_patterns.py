"""EXPERIMENT ONLY. Palindromes Pal over {a,b} (lambda included).
For every pair x != y with |x|,|y| <= LX, search for a pattern pair in Cg(x,y)
that conflicts in Pal:
  one hole : (s x t, s y t)
  two holes: (s x m y t, s y m x t), (s x m x t, s y m y t), (s x m x t, s x m y t) ...
A pair p != q of words that are BOTH palindromes shares the context (lambda,lambda)
and, since the syntactic congruence of Pal is trivial (proved in 15), they conflict.
We only look for this sufficient form of conflict (both palindromes).
Bounds: |s|,|t| <= LS, |m| <= LM. Absence of a witness proves nothing."""
import itertools, sys
LX, LS, LM = 4, 5, 3
A = "ab"
def words(n): return [""] + ["".join(t) for k in range(1, n+1) for t in itertools.product(A, repeat=k)]
ispal = lambda w: w == w[::-1]
W = words(LS); M = words(LM)
X = [w for w in words(LX) if w]
fail = []
for x, y in itertools.combinations(X, 2):
    found = None
    for s in W:
        for t in W:
            p, q = s + x + t, s + y + t
            if p != q and ispal(p) and ispal(q): found = ("1hole", s, t); break
        if found: break
    if not found:
        for s in W:
            for t in W:
                for m in M:
                    for (c1, c2, d1, d2) in [(x, y, y, x), (x, x, y, y), (x, x, x, y), (x, x, y, x)]:
                        p, q = s + c1 + m + c2 + t, s + d1 + m + d2 + t
                        if p != q and ispal(p) and ispal(q): found = ("2hole", s, m, t, c1, c2, d1, d2); break
                    if found: break
                if found: break
            if found: break
    if not found: fail.append((x, y))
print(f"pairs: {len(X)*(len(X)-1)//2}, without witness: {len(fail)}")
for f in fail[:20]: print("  no witness:", f)
