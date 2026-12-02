#!/usr/bin/env python3
"""Top-down closure sweep and self-consistent short families (direction 1, 2026-12-02, part 2).

For random acyclic grammars (productions refer only to later nonterminals, so index
order is topological) and kernel SPPs Y (kernels of at most 2 words), test:
  (S1) Sweep lemma: on the LINEARIZED grammar, one sweep in topological order,
       X_A := Ctx_X(A)^{<|}, gives a fixed point of Phi that is an SPP with X ⊇ Y.
       (On the original grammar this may fail when a right-hand side repeats a
       nonterminal; failures are counted, not treated as errors.)
  (S2) Theorem D6: with K*_A = X_A ∩ Sigma^{<=kappa}, whenever
       K*_A ⊆ Ctx_{K*}(A)^{<|} ⊆ K*_A^{|><|} for every A that occurs as a sibling
       (in a right-hand side with at least two nonterminals), the family
       (Ctx_{K*}(A)^{<|})_A is an SPP containing L(G,A).
  (S3) Counts how often the self-consistency condition of D6 holds with this K*.
Usage: python3 -I check_sweep.py [trials] [seed]
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_sibling_replacement as M  # noqa: E402
from check_fixed_point_gs import is_spp, phi, linearize  # noqa: E402


def sweep(N, P, L, Y, reach, SUB):
    X = {A: set(Y[A]) for A in N}
    for A in sorted(reach):                     # topological order
        C = M.derivational(N, P, X)
        X[A] = M.closure_ctx(L, C[A], SUB) if C[A] else set()
    return X


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng = random.Random(seed)
    st = dict(spp=0, lin_sweep_ok=0, lin_sweep_fail=0, orig_sweep_ok=0, orig_sweep_fail=0,
              d6_selfcons=0, d6_fail=0)
    for _ in range(trials):
        N, P = M.gen_grammar(rng)
        LG = M.langs(N, P)
        L = LG[0]
        if not L or max(len(w) for w in L) > 12:
            continue
        SUB = M.subs(L)
        words = sorted(SUB - {''}, key=lambda w: (len(w), w))[:25]
        cand = {}
        for A in N:
            cs = []
            for k in (1, 2):
                for K in itertools.combinations(words, k):
                    KR = M.kernel_ctx(L, K)
                    if not KR:
                        continue
                    Yc = M.closure_ctx(L, KR, SUB)
                    if LG[A] <= Yc:
                        cs.append((K, frozenset(Yc)))
            cand[A] = cs
        if any(not cand[A] for A in N):
            continue
        for cnt, ch in enumerate(itertools.product(*[cand[A] for A in N])):
            if cnt >= 3000:
                break
            Y = {A: set(ch[A][1]) for A in N}
            CY = M.derivational(N, P, Y)
            reach = [A for A in N if CY[A]]
            if not is_spp(P, L, Y, reach):
                continue
            st['spp'] += 1
            kappa = max(len(e) for A in N for e in ch[A][0])
            for tag in ('orig', 'lin'):
                rho, NN, PP, YY = 1, N, P, Y
                if tag == 'lin':
                    NN, PP, rho = linearize(N, P)
                    YY = {A: Y[A // rho] for A in NN}
                C0 = M.derivational(NN, PP, YY)
                rr = [A for A in NN if C0[A]]
                X = sweep(NN, PP, L, YY, rr, SUB)
                Xf = phi(NN, PP, L, X, SUB)
                ok = (all(Xf[A] == X[A] for A in rr) and is_spp(PP, L, X, rr)
                      and all(YY[A] <= X[A] for A in rr))
                st[tag + ('_sweep_ok' if ok else '_sweep_fail')] += 1
                if tag == 'lin' and not ok:
                    print('S1 FAILURE on linearized grammar:', sorted(L, key=len), P)
                if tag == 'lin' and ok:
                    Ks = {A: {w for w in X[A] if len(w) <= kappa} for A in NN}
                    CK = M.derivational(NN, PP, Ks)
                    Z = {A: (M.closure_ctx(L, CK[A], SUB) if CK[A] else set()) for A in NN}
                    sib = {s for A in NN for r in PP[A]
                                   if sum(isinstance(t, int) for t in r) >= 2
                                   for s in r if isinstance(s, int)}
                    selfcons = all(Ks[A] and Ks[A] <= Z[A] and
                                   Z[A] <= M.closure_ctx(L, M.kernel_ctx(L, sorted(Ks[A])), SUB)
                                   for A in rr if A in sib)
                    if selfcons:
                        st['d6_selfcons'] += 1
                        good = is_spp(PP, L, Z, rr) and all(LG[A // rho] <= Z[A] for A in rr)
                        if not good:
                            st['d6_fail'] += 1
                            print('D6 FAILURE:', sorted(L, key=len), P)
            break
    print(st)
    bad = st['lin_sweep_fail'] + st['d6_fail']
    print('ALL OK' if bad == 0 else 'FAILURES')
    sys.exit(0 if bad == 0 else 1)


if __name__ == '__main__':
    main()
