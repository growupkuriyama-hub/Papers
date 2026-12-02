#!/usr/bin/env python3
"""Principal kernel closures (direction 1, 2026-12-02, part 4).

Theorem P: let (G,K) be a kernel presentation of a finite language L and A a
nonterminal whose closure Y_A = K_A^{|><|} is principal, i.e. Y_A = {g}^{|><|}
for some word g (of any length). Then every t ∉ Y_A is rejected by a context
(p,q) ∈ K_A^{|>} with |p|,|q| <= rho|N|max(kappa,1).

Random test: acyclic grammars, kernel SPPs with kernels of at most 2 words. For
every reachable A with principal Y_A, compute the least B such that
D_B(K_A)^{<|} = Y_A (contexts with both sides of length <= B) and check
B <= rho|N|max(kappa,1). Also reports how many closures are principal although
|K_A| = 2, and checks that in J_n (tools/check_split_family.py) the closures of
A and C are not principal.
Usage: python3 -I check_principal.py [trials] [seed]
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_sibling_replacement as M  # noqa: E402
from check_fixed_point_gs import is_spp  # noqa: E402
import check_split_family as SF  # noqa: E402


def all_ctxs(L):
    out = set()
    for w in L:
        for i in range(len(w) + 1):
            for j in range(i, len(w) + 1):
                out.add((w[:i], w[j:]))
    return out


def principal_generator(L, Y, SUB):
    for g in sorted(Y, key=len):
        if M.closure_ctx(L, M.ctxs_of(L, g), SUB) == Y:
            return g
    return None


def least_side_bound(L, KR, Y, SUB):
    maxlen = max(len(w) for w in L)
    for B in range(maxlen + 1):
        C = {(p, q) for (p, q) in KR if len(p) <= B and len(q) <= B}
        if C and M.closure_ctx(L, C, SUB) == Y:
            return B
    return None


def random_part(trials, seed):
    rng = random.Random(seed)
    st = dict(closures=0, principal=0, principal_k2=0, fail=0, nonprincipal=0)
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
                        cs.append((K, frozenset(Yc), KR))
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
            rho = max(len(r) for A in N for r in P[A])
            kappa = max(len(e) for A in N for e in ch[A][0])
            bound = rho * len(N) * max(kappa, 1)
            for A in reach:
                st['closures'] += 1
                g = principal_generator(L, Y[A], SUB)
                if g is None:
                    st['nonprincipal'] += 1
                    continue
                st['principal'] += 1
                if len(ch[A][0]) == 2:
                    st['principal_k2'] += 1
                B = least_side_bound(L, ch[A][2], Y[A], SUB)
                if B is None or B > bound:
                    st['fail'] += 1
                    print('FAILURE', sorted(L, key=len), P, A, ch[A][0], g, B, bound)
            break
    return st


def jn_part(n):
    J, *_ = SF.build(n)
    def clos(K):
        return SF.kernel_closure(J, K)
    def principal(Y):
        for g in Y:
            if SF.closure_of_contexts(J, SF.ctxs(J, g)) == Y:
                return True
        return False
    YA = clos([('a1',), ('a2',)])
    YC = clos([('k1',), ('k2',)])
    return (not principal(YA)) and (not principal(YC))


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    st = random_part(trials, seed)
    print(st)
    jn = all(jn_part(n) for n in (1, 2, 3))
    print('J_n (n=1..3): closures of A and C are non-principal:', jn)
    ok = st['fail'] == 0 and jn
    print('ALL OK' if ok else 'FAILURES')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
