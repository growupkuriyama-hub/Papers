#!/usr/bin/env python3
"""Random check of Theorem R1 (research/REVERSE_GAP_EXPLORATION_2026-11-30.md, Section 9).

For random acyclic CFGs G with finite L = L(G,0) such that every useful
nonterminal A has a one-word kernel k_A of minimal length with
{k_A}^{RL} = X_A := L(G,A)^{RL} (a very weak 1-FKP presentation), put
  kappa = max |k_A|,  d = the largest depth of a derivation tree,
  mstar = 2 d rho max(kappa,1)        (bound on kernelised outsiders),
  lambda_S = 0, lambda_sigma = max over A -> alpha sigma beta of
      lambda_A + |alpha beta|, a nonterminal of alpha beta counting
      max(kappa, mstar)               (the recursion used in the proof),
  C_A = contexts of k_A of length <= lambda_A,  F_A = C_A^<|,
and check that (F_A) is a sound pre-fixed point.  It also runs the
kernelisation step of the proof on random factors (replace maximal
constituents inside an occurrence by kernel words) and checks
D(xhat) <= D(x), the length bound and membership.
Also runs mstar = kappa (a sharper bound, not covered by the proof) and a
control with lambda = 0 that should fail often.
Usage: python3 -I tools/check_one_kernel_frames.py [trials] [seed]
"""
import random
import sys

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from check_radius_frames import factors, ctx_of, rand_grammar, yields, reachable  # noqa: E402


def trees(prods, m, limit=200):
    """All derivation trees (as (A, rhs, children)) for each nonterminal, capped."""
    T = {}
    for A in reversed(range(m)):
        out = []
        for B, rhs in prods:
            if B != A:
                continue
            parts = [[]]
            for s in rhs:
                opts = [s] if isinstance(s, str) else T[s]
                parts = [p + [o] for p in parts for o in opts][:limit]
            out += [(A, rhs, p) for p in parts]
        T[A] = out[:limit]
    return T


def yield_of(t):
    return t if isinstance(t, str) else ''.join(yield_of(c) for c in t[2])


def depth(t):
    return 0 if isinstance(t, str) else 1 + max([depth(c) for c in t[2]] + [0])


def kernelise(t, lo, hi, kern):
    """Return the string replacing [lo,hi) of yield(t): maximal subtrees
    inside the interval become kernel words."""
    out = []

    def walk(node, start):
        y = yield_of(node)
        end = start + len(y)
        if end <= lo or start >= hi:
            return
        if isinstance(node, str):
            out.append(node)
            return
        if lo <= start and end <= hi and y:
            out.append(kern[node[0]])
            return
        pos = start
        for c in node[2]:
            walk(c, pos)
            pos += len(yield_of(c))

    walk(t, 0)
    return ''.join(out)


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

    def clo_of(S):
        ctx = set.intersection(*(set(D[x]) for x in S))
        return frozenset(y for y in F if all(p + y + q in L for p, q in ctx))

    X, kern = {}, {}
    for A in useful:
        X[A] = clo_of(Y[A])
        ones = sorted((x for x in X[A] if clo_of({x}) == X[A]), key=lambda w: (len(w), w))
        if not ones:
            return 'skip'
        kern[A] = ones[0]
    kappa = max(len(k) for k in kern.values())
    rho = max(len(r) for _, r in prods)
    T = trees(prods, m)
    d = max(depth(t) for t in T[0])
    mstar = kappa if control == 'kappa' else 2 * d * rho * max(kappa, 1)
    M = max(kappa, mstar, 1)
    lamb = {A: 0 for A in useful}
    for A in ([] if control == 'zero' else sorted(useful)):
        for B, rhs in prods:
            if B == A:
                for i, s in enumerate(rhs):
                    if not isinstance(s, str):
                        other = sum(1 if isinstance(u, str) else M for j, u in enumerate(rhs) if j != i)
                        lamb[s] = max(lamb[s], lamb[A] + other)
    Fs = {}
    for A in useful:
        CA = {(p, q) for p, q in D[kern[A]] if len(p) + len(q) <= lamb[A]}
        Fs[A] = {y for y in F if all(p + y + q in L for p, q in CA)}
    ok = Fs[0] <= L
    for A, rhs in prods:
        part = {''}
        for s in rhs:
            part = {x + y for x in part for y in ({s} if isinstance(s, str) else Fs[s])}
        ok &= part <= Fs[A]
    # kernelisation step on random occurrences
    kok = True
    for t in rng.sample(T[0], min(5, len(T[0]))):
        w = yield_of(t)
        if not w:
            continue
        lo = rng.randrange(len(w))
        hi = rng.randrange(lo + 1, len(w) + 1)
        x = w[lo:hi]
        xh = kernelise(t, lo, hi, kern)
        kok &= (w[:lo] + xh + w[hi:]) in L
        Dxh = frozenset(ctx_of(xh, L)) if xh in F else frozenset()
        kok &= Dxh <= D[x]
        kok &= len(xh) <= 2 * d * rho * max(kappa, 1)
    nonvac = any(0 < lamb[A] < max(map(len, L)) - 1 for A in useful)
    return ok, kok, nonvac


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    for control in (False, 'kappa', 'zero'):
        rng = random.Random(seed)
        n = bad = kbad = nv = skip = 0
        for _ in range(trials):
            r = run(rng, control)
            if r is None:
                continue
            if r == 'skip':
                skip += 1
                continue
            n += 1
            ok, kok, nonvac = r
            bad += not ok
            kbad += not kok
            nv += nonvac
        label = {False: 'Theorem R1', 'kappa': 'sharper (mstar=kappa)', 'zero': 'control (lambda=0)'}[control]
        print(f'{label}: {n} one-kernel grammars ({skip} skipped: no one-word kernel), '
              f'{bad} not a sound pre-fixed point, {kbad} kernelisation failures, {nv} non-vacuous')


if __name__ == '__main__':
    main()
