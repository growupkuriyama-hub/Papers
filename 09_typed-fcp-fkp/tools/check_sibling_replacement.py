#!/usr/bin/env python3
"""Random tests for the sibling-replacement lemma (direction 1, 2026-12-02).

For an acyclic CFG G with finite L = L(G) and a kernel SPP Y_A = K_A^{|><|}:
  Ctx_Y(A): derivational contexts of A whose sibling slots are filled from Y;
  Ctx_K(A): the same with siblings from the kernels K.
Claims tested:
  (1) Ctx_Y(A) ⊆ K_A^{|>}                         (contexts accept the kernel closure)
  (2) Ctx_K(A)^{<|} = Ctx_Y(A)^{<|}               (sibling replacement)
  (3) if Ctx_Y(A)^{<|} = Y_A for every A ("derivationally determined"), then
      (Ctx_K(A)^{<|})_A is an SPP of G            (follows from (1),(2))
  (4) longest context in Ctx_K(A) <= (|N|-1)(rho-1)max(kappa,1)
It also counts how often kernel SPPs are derivationally determined.
Usage: python3 -I check_sibling_replacement.py [trials] [seed]
"""
import itertools
import random
import sys

SIGMA = 'ab'


def gen_grammar(rng):
    n = rng.randint(2, 4)
    N = list(range(n))           # 0 is initial; productions refer to larger indices only
    P = {}
    for A in N:
        rules = []
        for _ in range(rng.randint(1, 3)):
            ln = rng.randint(1, 3)
            rhs = []
            for _ in range(ln):
                if A + 1 < n and rng.random() < 0.5:
                    rhs.append(rng.randint(A + 1, n - 1))
                else:
                    rhs.append(rng.choice(SIGMA))
            rules.append(tuple(rhs))
        P[A] = list(dict.fromkeys(rules))
    return N, P


def langs(N, P):
    L = {}
    for A in reversed(N):
        out = set()
        for rhs in P[A]:
            parts = {''}
            for s in rhs:
                parts = {p + y for p in parts for y in (L[s] if isinstance(s, int) else {s})}
            out |= parts
        L[A] = out
    return L


def subs(L):
    S = set()
    for w in L:
        for i in range(len(w) + 1):
            for j in range(i, len(w) + 1):
                S.add(w[i:j])
    return S


def ctxs_of(L, x):
    return {(w[:i], w[i + len(x):]) for w in L for i in range(len(w) - len(x) + 1)
            if w[i:i + len(x)] == x}


def kernel_ctx(L, K):
    out = None
    for e in K:
        c = ctxs_of(L, e)
        out = c if out is None else out & c
    return out


def closure_ctx(L, C, SUB):
    """C^{<|} ∩ SUB; for nonempty C this is all of C^{<|}."""
    return {x for x in SUB if all((p + x + q) in L for (p, q) in C)}


def derivational(N, P, fill, start=0):
    """Contexts of every nonterminal along derivations, sibling slots filled from fill[B]."""
    C = {A: set() for A in N}
    C[start].add(('', ''))
    for A in N:                                   # topological order
        for (u, v) in list(C[A]):
            for rhs in P[A]:
                for i, s in enumerate(rhs):
                    if not isinstance(s, int):
                        continue
                    lefts = [''] if i == 0 else None
                    opts = []
                    for j, t in enumerate(rhs):
                        if j == i:
                            opts.append([None])
                        elif isinstance(t, int):
                            opts.append(sorted(fill[t]))
                        else:
                            opts.append([t])
                    for choice in itertools.product(*opts):
                        left = ''.join(choice[:i])
                        right = ''.join(choice[i + 1:])
                        C[s].add((u + left, right + v))
    return C


def trial(rng, stats):
    N, P = gen_grammar(rng)
    LG = langs(N, P)
    L = LG[0]
    if not L or max(len(w) for w in L) > 12:
        return
    # reduce: drop unreachable nonterminals' irrelevance by requiring all reachable & nonempty
    SUB = subs(L)
    cand = {}
    words = sorted(SUB - {''}, key=lambda w: (len(w), w))[:25]
    for A in N:
        cs = []
        for k in (1, 2):
            for K in itertools.combinations(words, k):
                KR = kernel_ctx(L, K)
                if not KR:
                    continue
                Y = closure_ctx(L, KR, SUB)
                if LG[A] <= Y:
                    cs.append((K, KR, frozenset(Y)))
        if not cs:
            return
        rng.shuffle(cs)
        cand[A] = cs[:6]
    for choice in itertools.product(*[cand[A] for A in N]):
        K = {A: choice[A][0] for A in N}
        Y = {A: set(choice[A][2]) for A in N}
        KR = {A: choice[A][1] for A in N}
        # SPP check
        if not Y[0] <= L:
            continue
        ok = True
        for A in N:
            for rhs in P[A]:
                parts = {''}
                for s in rhs:
                    parts = {p + y for p in parts for y in (Y[s] if isinstance(s, int) else {s})}
                if not parts <= Y[A]:
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        stats['spp'] += 1
        CY = derivational(N, P, Y)
        CK = derivational(N, P, {A: set(K[A]) for A in N})
        reachable = [A for A in N if CY[A]]
        for A in reachable:
            if not CY[A] <= KR[A]:
                stats['fail1'] += 1
                print('FAIL (1)', P, K, A)
            if closure_ctx(L, CK[A], SUB) != closure_ctx(L, CY[A], SUB):
                stats['fail2'] += 1
                print('FAIL (2)', P, K, A)
        rho = max(len(r) for A in N for r in P[A])
        kappa = max(len(e) for A in N for e in K[A])
        bound = (len(N) - 1) * (rho - 1) * max(kappa, 1)
        ell = max((len(u) + len(v) for A in reachable for (u, v) in CK[A]), default=0)
        if ell > bound:
            stats['fail4'] += 1
            print('FAIL (4)', P, K, ell, bound)
        det = all(closure_ctx(L, CY[A], SUB) == Y[A] for A in reachable)
        if det:
            stats['det'] += 1
            X = {A: closure_ctx(L, CK[A], SUB) for A in reachable}
            good = X[0] <= L
            for A in reachable:
                for rhs in P[A]:
                    parts = {''}
                    for s in rhs:
                        parts = {p + y for p in parts for y in (X[s] if isinstance(s, int) else {s})}
                    if not parts <= X[A]:
                        good = False
            if not good:
                stats['fail3'] += 1
                print('FAIL (3)', P, K)
        else:
            stats['nondet'] += 1
        return


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng = random.Random(seed)
    stats = dict(spp=0, det=0, nondet=0, fail1=0, fail2=0, fail3=0, fail4=0)
    for _ in range(trials):
        trial(rng, stats)
    print(stats)
    bad = stats['fail1'] + stats['fail2'] + stats['fail3'] + stats['fail4']
    print('ALL OK' if bad == 0 else 'FAILURES')
    sys.exit(0 if bad == 0 else 1)


if __name__ == '__main__':
    main()
