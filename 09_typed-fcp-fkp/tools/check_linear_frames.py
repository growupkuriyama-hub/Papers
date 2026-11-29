#!/usr/bin/env python3
"""Random check: finite languages of acyclic linear CFGs have short frames.

Claim (research/REVERSE_GAP_EXPLORATION_2026-11-30.md, Section 6): if G is a
linear CFG (every right-hand side has at most one nonterminal) without useful
cycles that change the context, generating a finite language L, and C_A is the
set of derivation contexts (u,v) with S =>* uAv (S initial), then
(C_A^<|)_A is a sound pre-fixed point (relative to L), and every context in
C_A has length <= (|N|-1)(rho-1).
The script draws random acyclic linear grammars (nonterminals 0..m-1, a
production of A may only use B > A, so there are no cycles), and checks
  * soundness: C_S^<| is contained in L for initial S (it contains (eps,eps));
  * pre-fixed point: u C_B^<| v is contained in C_A^<| for A -> u B v,
    and w in C_A^<| for A -> w;
  * the length bound.
C^<| is computed inside the finite set of factors of L (enough, as every
member of C^<| for nonempty C is a factor of a word of L).
Usage: python3 -I tools/check_linear_frames.py [trials] [seed]
"""
import random
import sys


def lang(prods, m):
    L = {}
    for A in reversed(range(m)):
        out = set()
        for B, (u, X, v) in prods:
            if B != A:
                continue
            if X is None:
                out.add(u)
            else:
                out |= {u + x + v for x in L[X]}
        L[A] = out
    return L


def deriv_contexts(prods, m, init):
    C = {A: set() for A in range(m)}
    C[init].add(('', ''))
    for A in range(m):  # topological: productions go to larger indices
        for B, (u, X, v) in prods:
            if B == A and X is not None:
                for p, q in C[A]:
                    C[X].add((p + u, v + q))
    return C


def factors(L):
    out = set()
    for w in L:
        for i in range(len(w) + 1):
            for j in range(i, len(w) + 1):
                out.add(w[i:j])
    return out


def frame_closure(C, Lset, F):
    return {x for x in F if all(p + x + q in Lset for p, q in C)}


def trial(rng):
    m = rng.randint(2, 6)
    alpha = 'ab'
    prods = []
    for A in range(m):
        for _ in range(rng.randint(1, 3)):
            if A < m - 1 and rng.random() < 0.7:
                X = rng.randint(A + 1, m - 1)
                u = ''.join(rng.choice(alpha) for _ in range(rng.randint(0, 2)))
                v = ''.join(rng.choice(alpha) for _ in range(rng.randint(0, 2)))
                prods.append((A, (u, X, v)))
            else:
                w = ''.join(rng.choice(alpha) for _ in range(rng.randint(0, 3)))
                prods.append((A, (w, None, '')))
    Ls = lang(prods, m)
    L = Ls[0]
    if not L:
        return True, None
    # keep only useful nonterminals: productive and reachable
    C = deriv_contexts(prods, m, 0)
    useful = {A for A in range(m) if Ls[A] and C[A]}
    prods = [(A, r) for A, r in prods
             if A in useful and (r[1] is None or r[1] in useful)]
    C = deriv_contexts(prods, m, 0)
    F = factors(L)
    X = {A: frame_closure(C[A], L, F) for A in useful}
    ok = X[0] <= L
    for A, (u, B, v) in prods:
        if B is None:
            ok &= u in X[A]
        else:
            ok &= {u + x + v for x in X[B]} <= X[A]
    rho = max(len(u) + len(v) + (0 if B is None else 1) for _, (u, B, v) in prods)
    ell = max((len(p) + len(q) for A in useful for p, q in C[A]), default=0)
    ok &= ell <= (len(useful) - 1) * (rho - 1) if len(useful) > 1 else ell == 0
    return ok, (len(useful), rho, ell, len(L))


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng = random.Random(seed)
    bad = 0
    nontrivial = 0
    for _ in range(trials):
        ok, info = trial(rng)
        if info is not None:
            nontrivial += 1
        if not ok:
            bad += 1
            print('FAIL', info)
    print(f'{trials} grammars, {nontrivial} with nonempty language, {bad} failures')
    print('ALL OK' if bad == 0 else 'SOME CHECK FAILED')
    sys.exit(0 if bad == 0 else 1)


if __name__ == '__main__':
    main()
