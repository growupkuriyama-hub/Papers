#!/usr/bin/env python3
"""Random check of Theorem D (research/REVERSE_GAP_EXPLORATION_2026-11-30.md, Section 8).

For a random acyclic CFG G with finite L = L(G,0):
  * X_A = L(G,A)^{RL};  kappa_A = least t with ((X_A)_{<=t})^{RL} = X_A, and
    K_A = (X_A)_{<=kappa_A}  (a kernel of minimal maximal length);
  * mu = max over factors z of L of the least length of a word with the same
    set of contexts as z  (the distributional radius);
  * t(A) = length of the longest path from the initial symbol to A;
  * lambda_A: the sharp bound used in the proof, lambda_S = 0 and
    lambda_sigma = max over A -> alpha sigma beta of lambda_A + |alpha beta|,
    each nonterminal in alpha beta counting max(kappa, mu, 1); this is at most
    t(A) * rho * max(kappa, mu, 1);  C_A = contexts of K_A of length
    <= lambda_A,  F_A = C_A^<|.
Theorem D says (F_A) is a sound pre-fixed point.  The script checks this, and
also, as a control, that taking lambda_A = 0 for all A breaks it often.
It reports how often lambda is below the longest context of L (non-vacuous).
Usage: python3 -I tools/check_radius_frames.py [trials] [seed]
"""
import itertools
import random
import sys


def factors(L):
    return {w[i:j] for w in L for i in range(len(w) + 1) for j in range(i, len(w) + 1)}


def ctx_of(x, L):
    out = set()
    for w in L:
        k = w.find(x)
        while k != -1:
            out.add((w[:k], w[k + len(x):]))
            k = w.find(x, k + 1)
    return out


def rand_grammar(rng, m):
    prods = []
    for A in range(m):
        for _ in range(rng.randint(1, 3)):
            rhs, nts = [], 0
            for _ in range(rng.randint(1, 3)):
                if A < m - 1 and nts < 2 and rng.random() < 0.55:
                    rhs.append(rng.randint(A + 1, m - 1))
                    nts += 1
                else:
                    rhs.append(rng.choice('ab'))
            prods.append((A, tuple(rhs)))
    return prods


def yields(prods, m):
    Y = {}
    for A in reversed(range(m)):
        out = set()
        for B, rhs in prods:
            if B == A:
                part = {''}
                for s in rhs:
                    part = {x + y for x in part for y in ({s} if isinstance(s, str) else Y[s])}
                out |= part
        Y[A] = out
    return Y


def reachable(prods, m):
    R = {0}
    for A in range(m):
        if A in R:
            for B, rhs in prods:
                if B == A:
                    R |= {s for s in rhs if not isinstance(s, str)}
    return R


def run(rng, control=False):
    m = rng.randint(2, 5)
    prods = rand_grammar(rng, m)
    Y = yields(prods, m)
    L = Y[0]
    if not L or max(map(len, L)) > 12:
        return None
    useful = [A for A in reachable(prods, m) if Y[A]]
    prods = [(A, r) for A, r in prods if A in useful and all(isinstance(s, str) or s in useful for s in r)]
    F = factors(L)
    D = {z: frozenset(ctx_of(z, L)) for z in F}
    # distributional radius
    shortest = {}
    for z in sorted(F, key=len):
        shortest.setdefault(D[z], len(z))
    mu = max(shortest[D[z]] for z in F)

    def clo(S):
        ctx = set.intersection(*(set(D[x]) for x in S))
        return frozenset(y for y in F if all(p + y + q in L for p, q in ctx)), ctx

    X, K, kap = {}, {}, {}
    for A in useful:
        XA, _ = clo(Y[A])
        X[A] = XA
        for t in range(0, 13):
            Kt = {x for x in XA if len(x) <= t}
            if Kt and clo(Kt)[0] == XA:
                K[A], kap[A] = Kt, t
                break
    kappa = max(kap.values())
    rho = max(len(r) for _, r in prods)
    # longest path ranks
    t = {A: 0 for A in useful}
    for A in sorted(useful):
        for B, rhs in prods:
            if B == A:
                for s in rhs:
                    if not isinstance(s, str):
                        t[s] = max(t[s], t[A] + 1)
    M = max(kappa, mu, 1)
    # sharp bound used by the proof: lambda_S = 0 and
    # lambda_sigma >= lambda_A + (other symbols of the right-hand side, a nonterminal counting M)
    lamb = {A: 0 for A in useful}
    for A in sorted(useful):
        for B, rhs in prods:
            if B == A:
                for i, s in enumerate(rhs):
                    if not isinstance(s, str):
                        other = sum(1 if isinstance(u, str) else M for j, u in enumerate(rhs) if j != i)
                        lamb[s] = max(lamb[s], lamb[A] + other)
    Fset = {}
    for A in useful:
        lam = 0 if control else lamb[A]
        CA = set.intersection(*(set(D[k]) for k in K[A]))
        CA = {(p, q) for p, q in CA if len(p) + len(q) <= lam}
        Fset[A] = {y for y in F if all(p + y + q in L for p, q in CA)} if CA else None
    ok = Fset[0] is not None and Fset[0] <= L
    for A, rhs in prods:
        if Fset[A] is None or any(not isinstance(s, str) and Fset[s] is None for s in rhs):
            ok = False
            continue
        part = {''}
        for s in rhs:
            part = {x + y for x in part for y in ({s} if isinstance(s, str) else Fset[s])}
        ok &= part <= Fset[A]
    maxctx = max(len(w) for w in L)
    nonvac = any(0 < lamb[A] < maxctx - 1 for A in useful)
    return ok, nonvac, mu, kappa


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    for control in (False, True):
        rng = random.Random(seed)
        n = bad = nonvac = 0
        for _ in range(trials):
            r = run(rng, control)
            if r is None:
                continue
            n += 1
            ok, nv, mu, kappa = r
            bad += not ok
            nonvac += nv
        label = 'control (lambda=0)' if control else 'Theorem D'
        print(f'{label}: {n} grammars, {bad} not a sound pre-fixed point, {nonvac} with a non-vacuous bound')
    print('done')


if __name__ == '__main__':
    main()
