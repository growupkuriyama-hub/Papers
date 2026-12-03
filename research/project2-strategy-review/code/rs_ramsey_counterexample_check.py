"""Finite sanity check for the counterexample to the RS-Ramsey conjecture
(06_PROOF_ATTEMPTS.md, Proposition A5-R).
L = L1 u L2,  L1 = { c^(X+Y) a^X b^Y },  L2 = { e a^X b^Y g^Y h^X }.
Checks on words of length <= N:
 (1) for factors a^k b^l (1<=k,l<=6): they share a context iff k+l = k'+l';
 (2) their (truncated) distributions are pairwise distinct;
 (3) for t, p with 1<=t,p<=3, x=a^t b^(t+p), y=a^(t+p) b^t share a context
     and have different distributions.
Truncation can only hide contexts, so 'share' and 'distinct' found here are
genuine; the 'iff' in (1) is checked only for the listed range."""
N = 40
L = set()
for X in range(N):
    for Y in range(N):
        w1 = "c" * (X + Y) + "a" * X + "b" * Y
        w2 = "e" + "a" * X + "b" * Y + "g" * Y + "h" * X
        if len(w1) <= N: L.add(w1)
        if len(w2) <= N: L.add(w2)

def D(x):
    out = set()
    for w in L:
        start = w.find(x)
        while start != -1:
            out.add((w[:start], w[start + len(x):]))
            start = w.find(x, start + 1)
    return frozenset(out)

fac = {(k, l): D("a" * k + "b" * l) for k in range(1, 7) for l in range(1, 7)}
ok = True
for p in fac:
    for q in fac:
        if p >= q: continue
        share = bool(fac[p] & fac[q])
        if share != (sum(p) == sum(q)):
            ok = False; print("share mismatch", p, q, share)
        if fac[p] == fac[q]:
            ok = False; print("equal distributions", p, q)
for t in range(1, 4):
    for pp in range(1, 4):
        x = D("a" * t + "b" * (t + pp)); y = D("a" * (t + pp) + "b" * t)
        if not (x & y) or x == y:
            ok = False; print("pair check failed", t, pp)
print("all checks passed" if ok else "some checks FAILED", f"(N={N}, |L|={len(L)})")
