"""EXPERIMENT ONLY for Corollary N1.3: psi(a)=a, psi(b)=pc embeds the
conflicts of D_1 into L_if. For all w1,w2 in {a,b}^+ of length <= 6 that
conflict in D_1 (same d, different bicyclic image), check that
psi(w1), psi(w2) share the context (a^m, (pc)^n p) and are separated by
a context of the same form."""
import itertools
from hier_lib import bic_of, in_ifthen
psi = lambda w: w.replace("b", "pc")
words = ["".join(t) for n in range(1, 7) for t in itertools.product("ab", repeat=n)]
bad = 0; cnt = 0
for w1, w2 in itertools.combinations(words, 2):
    P, Q = bic_of(w1), bic_of(w2)
    if P == Q or P[1] - P[0] != Q[1] - Q[0]: continue
    cnt += 1
    m = max(P[0], Q[0]); n = m - P[0] + P[1]
    share = in_ifthen("a"*m + psi(w1) + "pc"*n + "p") and in_ifthen("a"*m + psi(w2) + "pc"*n + "p")
    m2 = min(P[0], Q[0]); 
    sep = False
    for mm in range(0, m + 1):
        r1 = in_ifthen("a"*mm + psi(w1) + "pc"*(mm - P[0] + P[1]) + "p") if mm >= P[0] else False
        r2 = in_ifthen("a"*mm + psi(w2) + "pc"*(mm - Q[0] + Q[1]) + "p") if mm >= Q[0] else False
        # same context: both use n' = mm - debt + rise, equal since d equal
        if r1 != r2: sep = True; break
    if not (share and sep):
        bad += 1; print("FAIL", w1, w2)
print(f"conflicting D_1 pairs checked: {cnt}, failures: {bad}")
