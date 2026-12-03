"""Exact check of the conservation law (Theorem C) by brute force.

Per-question outcomes: 's' (simple subject), 'cH' (complex subject, main-aux
fronted form), 'cL' (complex subject, first-aux fronted form).
World H: s w.p. 1-rho, cH w.p. rho.
World L: s w.p. 1-rho, cL w.p. rho.
World C: s w.p. 1.
Declaratives are identically distributed in all three worlds, hence ancillary;
they are omitted (they cannot change any likelihood ratio).

For every deterministic learner f: {s,cH,cL}^m -> {H,L,C}, the quantity
S(f) = P_H(f=H) + P_L(f=L) + P_C(f=C) is maximised pointwise by choosing,
for each data sequence x, a world maximising P_w(x).  We compute that maximum
exactly (with fractions) and compare with 1 + 2(1-(1-rho)^m).
We also enumerate all learners exhaustively for m <= 2 as a sanity check.
"""
from fractions import Fraction
from itertools import product
import sys


def probs(world, x, rho):
    p = Fraction(1)
    for o in x:
        if world == 'H':
            p *= (1 - rho) if o == 's' else (rho if o == 'cH' else 0)
        elif world == 'L':
            p *= (1 - rho) if o == 's' else (rho if o == 'cL' else 0)
        else:
            p *= 1 if o == 's' else 0
    return p


def max_sum(m, rho):
    tot = Fraction(0)
    for x in product(['s', 'cH', 'cL'], repeat=m):
        tot += max(probs(w, x, rho) for w in 'HLC')
    return tot


def exhaustive(m, rho):
    xs = list(product(['s', 'cH', 'cL'], repeat=m))
    best = Fraction(-1)
    for f in product('HLC', repeat=len(xs)):
        s = sum(probs(f[i], x, rho) for i, x in enumerate(xs))
        best = max(best, s)
    return best


def main():
    ok = True
    for rho in [Fraction(1, 2), Fraction(1, 10), Fraction(1, 1000)]:
        for m in range(0, 8):
            got = max_sum(m, rho)
            bound = 1 + 2 * (1 - (1 - rho) ** m)
            flag = (got == bound)
            ok &= flag
            print(f"rho={rho} m={m} max_f S(f)={float(got):.6f} bound={float(bound):.6f} equal={flag}")
    for rho in [Fraction(1, 3)]:
        for m in range(0, 3):
            e = exhaustive(m, rho)
            b = 1 + 2 * (1 - (1 - rho) ** m)
            ok &= (e == b)
            print(f"[exhaustive] rho={rho} m={m} best={e} bound={b} equal={e == b}")
    print("ALL EQUAL" if ok else "MISMATCH")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
