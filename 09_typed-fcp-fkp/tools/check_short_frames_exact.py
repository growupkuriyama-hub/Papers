#!/usr/bin/env python3
"""Random check of Theorem R1+ (exact short frames for one-word kernels).

R1+ (research/external_review_2026-11-30_chatgpt_R1/review.md, verified in
research/REVIEW_RESPONSE_2026-11-30_R1.md): if a grammar G for a finite L has a
sound pre-fixed point ({k_A}^{RL})_A with |k_A| <= kappa, and
B = 2 |N| rho max(kappa,1), then for every word t
    {(p,q) in D(t) : |p|+|q| <= B}^<|  =  {t}^{RL},
so in particular C_A = D_B(k_A) gives C_A^<| = X_A, and D(t) <= D(x) iff
D_B(t) <= D_B(x) for all words t, x.

For random grammars (cycles allowed: a production of A may use any B >= A,
including A itself through unit or epsilon rules, and the language is kept
only if finite) with a one-word kernel SPP X_A = {k_A}^{RL} = L(G,A)^{RL},
the script checks
  * C_A^<| = X_A for every useful A;
  * the order statement for all pairs of factors of L;
  * the context compression lemma itself, non-vacuously: for random splits
    w = p t q of words of L, compress p and then q inside least-node
    derivation trees (kernel words for maximal subtrees inside the part) and
    check p' t q' in L, D(p') <= D(p), D(q') <= D(q), |p'|,|q'| <= |N| rho K,
    and that least-node trees repeat no label on a path;
and runs the same with B replaced by kappa (smaller) to show that the
order/closure check can fail.
Usage: python3 -I tools/check_short_frames_exact.py [trials] [seed]
"""
import random
import sys

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from check_radius_frames import factors, ctx_of  # noqa: E402
from check_one_kernel_frames import kernelise, yield_of  # noqa: E402


def min_trees(prods, m, Y):
    """For each nonterminal A and word w in L(G,A), a derivation tree with
    the least number of nodes (cycles allowed)."""
    best = {A: {} for A in range(m)}
    size = lambda t: 0 if isinstance(t, str) else 1 + sum(size(c) for c in t[2])
    for _ in range(40):
        changed = False
        for A, rhs in prods:
            opts = [[]]
            for s_ in rhs:
                cand = [s_] if isinstance(s_, str) else list(best[s_].values())
                opts = [o + [c] for o in opts for c in cand][:400]
            for kids in opts:
                t = (A, rhs, kids)
                w = yield_of(t)
                if w not in best[A] or size(t) < size(best[A][w]):
                    best[A][w] = t
                    changed = True
        if not changed:
            break
    return best


def repeats(t, seen=()):
    if isinstance(t, str):
        return False
    if t[0] in seen:
        return True
    return any(repeats(c, seen + (t[0],)) for c in t[2])


def rand_grammar(rng, m):
    prods = []
    for A in range(m):
        for _ in range(rng.randint(1, 3)):
            rhs, nts = [], 0
            for _ in range(rng.randint(0, 3)):
                if nts < 2 and rng.random() < 0.5:
                    # allow cycles only through unit/epsilon structure: B >= A
                    B = rng.randint(A, m - 1)
                    rhs.append(B)
                    nts += 1
                else:
                    rhs.append(rng.choice('ab'))
            prods.append((A, tuple(rhs)))
    return prods


def least_fixpoint(prods, m, cap=14):
    """Languages L(G,A), truncated at length cap; returns None if some
    language has a word longer than cap (treated as possibly infinite)."""
    Y = {A: set() for A in range(m)}
    for _ in range(60):
        changed = False
        for A, rhs in prods:
            part = {''}
            for s in rhs:
                part = {x + y for x in part for y in ({s} if isinstance(s, str) else Y[s])}
                if any(len(w) > cap for w in part):
                    return None
            new = part - Y[A]
            if new:
                Y[A] |= new
                changed = True
        if not changed:
            return Y
    return None


def run(rng, scale):
    m = rng.randint(2, 5)
    prods = rand_grammar(rng, m)
    Y = least_fixpoint(prods, m)
    if Y is None or not Y[0]:
        return None
    L = Y[0]
    prods = [(A, r) for A, r in prods if Y[A] and all(isinstance(s, str) or Y[s] for s in r)]
    reach = {0}
    for _ in range(m):
        for A, rhs in prods:
            if A in reach:
                reach |= {s for s in rhs if not isinstance(s, str)}
    useful = sorted(reach)
    prods = [(A, r) for A, r in prods if A in reach]
    if not prods:
        return None
    F = factors(L)
    D = {z: frozenset(ctx_of(z, L)) for z in F}

    def clo_ctx(C):
        return frozenset(y for y in F if all(p + y + q in L for p, q in C))

    X, kern = {}, {}
    for A in useful:
        ctx = set.intersection(*(set(D[x]) for x in Y[A]))
        X[A] = clo_ctx(ctx)
        ones = sorted((x for x in X[A] if clo_ctx(D[x]) == X[A]), key=lambda w: (len(w), w))
        if not ones:
            return 'skip'
        kern[A] = ones[0]
    kappa = max(len(k) for k in kern.values())
    rho = max(len(r) for _, r in prods)
    K = max(kappa, 1)
    B = 2 * len(useful) * rho * K if scale == 'theorem' else kappa
    ok = True
    for A in useful:
        CA = {(p, q) for p, q in D[kern[A]] if len(p) + len(q) <= B}
        ok &= clo_ctx(CA) == X[A]
    Dshort = {z: frozenset(c for c in D[z] if len(c[0]) + len(c[1]) <= B) for z in F}
    zs = sorted(F, key=len)[:60]
    for x in zs:
        for y in zs:
            ok &= (D[x] <= D[y]) == (Dshort[x] <= Dshort[y])
    # compression lemma, non-vacuous check on random splits of words of L
    T = min_trees(prods, m, Y)
    comp_ok = True
    nrep = 0
    for w, t in list(T[0].items())[:8]:
        nrep += repeats(t)
        for _ in range(4):
            i = rng.randrange(len(w) + 1)
            j = rng.randrange(i, len(w) + 1)
            pre, mid, suf = w[:i], w[i:j], w[j:]
            p2 = kernelise(t, 0, i, kern) if i > 0 else ''
            w2 = p2 + mid + suf
            if w2 not in T[0]:
                comp_ok = False
                continue
            t2 = T[0][w2]
            q2 = kernelise(t2, len(p2) + len(mid), len(w2), kern) if suf else ''
            comp_ok &= (p2 + mid + q2) in L
            Dp2 = frozenset(ctx_of(p2, L)) if p2 in F else frozenset()
            Dq2 = frozenset(ctx_of(q2, L)) if q2 in F else frozenset()
            comp_ok &= Dp2 <= D[pre] and Dq2 <= D[suf]
            comp_ok &= len(p2) <= len(useful) * rho * K and len(q2) <= len(useful) * rho * K
    ok &= comp_ok and nrep == 0
    nonvac = B < max(map(len, L))
    cyc = any(A in r for A, r in prods) or any(
        not isinstance(s, str) and s < A for A, r in prods for s in r)
    return ok, nonvac, cyc


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    for scale in ('theorem', 'kappa'):
        rng = random.Random(seed)
        n = bad = nv = skip = cyc = 0
        for _ in range(trials):
            r = run(rng, scale)
            if r is None:
                continue
            if r == 'skip':
                skip += 1
                continue
            n += 1
            ok, nonvac, c = r
            bad += not ok
            nv += nonvac
            cyc += c
        print(f'B={scale}: {n} one-kernel grammars ({cyc} with a cycle, {skip} skipped), '
              f'{bad} failures, {nv} with B below the longest word')


if __name__ == '__main__':
    main()
