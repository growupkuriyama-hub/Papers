#!/usr/bin/env python3
"""The split family J_n (direction 1, 2026-12-02, part 3).

Pointer languages (pointers are single letters):
  P_0 = {a, p0},  P_i = P_{i-1}P_{i-1} ∪ {p_i}      (pointer compressions of a^(2^n))
  Q_i: same with pointers q_i;  R_i, T_i: same over the letter b with pointers r_i, t_i.
  x = a^(2^n) is the only pointer-free word of P_n ∩ Q_n; z = b^(2^n) likewise for R_n ∩ T_n.
  J_n = {a1,a2}{k1,k2}  ∪  P_n k1  ∪  Q_n k2  ∪  a1 R_n  ∪  a2 T_n.

Checks (n = 1..3):
  (K) Kernel presentation G_n:  S -> A C | P_n k1 | Q_n k2 | a1 R_n | a2 T_n,
      A -> a1|a2, C -> k1|k2, P_i -> P_{i-1}P_{i-1} | p_i, P_0 -> a | p0 (same for Q,R,T),
      kernels K_S={a1 k1}, K_A={a1,a2}, K_C={k1,k2}, K_{P_i}={p_i}, ...
      L(G_n) = J_n, the closures K^{|><|} form an SPP (pre-fixed, sound), kappa = 2.
  (L) Lower bound for the same grammar: D(a1) ∩ D(a2) = {(λ,k1),(λ,k2),(λ,z)},
      D(k1) ∩ D(k2) = {(a1,λ),(a2,λ),(x,λ)}, xz ∉ J_n, and
      {w : w k1, w k2 ∈ J_n} = {a1,a2,x},  {u : a1 u, a2 u ∈ J_n} = {k1,k2,z}.
      Hence every context presentation over G_n has ell >= 2^n (see the memo).
  (I) Context presentation over the inlined grammar G''_n (S -> a1 C | a2 C | ...):
      the component of C becomes {k1,k2,z}, cut out by (a1,λ),(a2,λ).
  (C) Context presentation over the split grammar G'_n (S -> A C1 | A C2 | ...,
      C1 -> k1, C2 -> k2) with contexts of length <= n+1: L(G'_n) = J_n, the
      components C^{<|} form an SPP containing L(G'_n, B).
Words are tuples of tokens.
Usage: python3 -I check_split_family.py [nmax]
"""
import sys


def ptr(n, base, tag):
    """Levels of the pointer language over letter `base` with pointer tokens tag+i."""
    lv = [{(base,), (tag + '0',)}]
    for i in range(1, n + 1):
        prev = lv[-1]
        lv.append({u + v for u in prev for v in prev} | {(tag + str(i),)})
    return lv


def build(n):
    P, Q = ptr(n, 'a', 'p'), ptr(n, 'a', 'q')
    R, T = ptr(n, 'b', 'r'), ptr(n, 'b', 't')
    a1, a2, k1, k2 = ('a1',), ('a2',), ('k1',), ('k2',)
    J = {u + v for u in (a1, a2) for v in (k1, k2)}
    J |= {w + k1 for w in P[n]} | {w + k2 for w in Q[n]}
    J |= {a1 + w for w in R[n]} | {a2 + w for w in T[n]}
    return J, P, Q, R, T


def ctxs(L, x):
    out = set()
    for w in L:
        for i in range(len(w) - len(x) + 1):
            if w[i:i + len(x)] == x:
                out.add((w[:i], w[i + len(x):]))
    return out


def closure_of_contexts(L, C):
    out = None
    for (p, q) in C:
        s = {w[len(p):len(w) - len(q)] for w in L
             if len(w) >= len(p) + len(q) and w[:len(p)] == p and w[len(w) - len(q):] == q}
        out = s if out is None else out & s
    return out if out is not None else None


def kernel_closure(L, K):
    C = None
    for e in K:
        c = ctxs(L, e)
        C = c if C is None else C & c
    return closure_of_contexts(L, C)


def lang(G, B, memo):
    if B in memo:
        return memo[B]
    out = set()
    for rhs in G[B]:
        parts = {()}
        for s in rhs:
            if s in G:
                parts = {u + v for u in parts for v in lang(G, s, memo)}
            else:
                parts = {u + (s,) for u in parts}
        out |= parts
    memo[B] = out
    return out


def prefixed(G, X):
    for B, rules in G.items():
        for rhs in rules:
            parts = {()}
            for s in rhs:
                if s in G:
                    parts = {u + v for u in parts for v in X[s]}
                else:
                    parts = {u + (s,) for u in parts}
            if not parts <= X[B]:
                return False
    return True


def ptr_rules(G, n, base, tag, name):
    G[name + '0'] = [(base,), (tag + '0',)]
    for i in range(1, n + 1):
        G[name + str(i)] = [(name + str(i - 1), name + str(i - 1)), (tag + str(i),)]


def check(n):
    J, P, Q, R, T = build(n)
    x, z = ('a',) * 2 ** n, ('b',) * 2 ** n
    ok = True

    # (K) kernel presentation
    G = {'S': [('A', 'C'), ('P' + str(n), 'k1'), ('Q' + str(n), 'k2'),
               ('a1', 'R' + str(n)), ('a2', 'T' + str(n))],
         'A': [('a1',), ('a2',)], 'C': [('k1',), ('k2',)]}
    for nm, base, tag in (('P', 'a', 'p'), ('Q', 'a', 'q'), ('R', 'b', 'r'), ('T', 'b', 't')):
        ptr_rules(G, n, base, tag, nm)
    K = {'S': [('a1', 'k1')], 'A': [('a1',), ('a2',)], 'C': [('k1',), ('k2',)]}
    for nm, tag in (('P', 'p'), ('Q', 'q'), ('R', 'r'), ('T', 't')):
        for i in range(n + 1):
            K[nm + str(i)] = [(tag + str(i),)]
    memo = {}
    k_lang = lang(G, 'S', memo) == J
    Y = {B: kernel_closure(J, K[B]) for B in G}
    k_spp = prefixed(G, Y) and Y['S'] <= J and all(memo[B] <= Y[B] for B in G)
    kappa = max(len(e) for B in K for e in K[B])
    N, rho = len(G), max(len(r) for B in G for r in G[B])
    ok &= k_lang and k_spp
    # exact closures as stated in the proof of Prop. 4.8(a) (corrected 2026-12-02):
    # below the top level the closure is the yield; at the top level it gains
    # the two short siblings (a1,a2 for P,Q; k1,k2 for R,R').
    exact = Y['A'] == {('a1',), ('a2',)} and Y['C'] == {('k1',), ('k2',)} and Y['S'] == J
    for nm, lv, extra in (('P', P, {('a1',), ('a2',)}), ('Q', Q, {('a1',), ('a2',)}),
                          ('R', R, {('k1',), ('k2',)}), ('T', T, {('k1',), ('k2',)})):
        for i in range(n + 1):
            exact &= Y[nm + str(i)] == (lv[i] | extra if i == n else lv[i])
    ok &= exact

    # (L) same-grammar lower bound facts
    DA = ctxs(J, ('a1',)) & ctxs(J, ('a2',))
    DC = ctxs(J, ('k1',)) & ctxs(J, ('k2',))
    l1 = DA == {((), ('k1',)), ((), ('k2',)), ((), z)}
    l2 = DC == {(('a1',), ()), (('a2',), ()), (x, ())}
    l3 = (x + z) not in J
    l4 = {w[:-1] for w in J if w[-1:] == ('k1',) and w[:-1] + ('k2',) in J} == {('a1',), ('a2',), x}
    l5 = {w[1:] for w in J if w[:1] == ('a1',) and ('a2',) + w[1:] in J} == {('k1',), ('k2',), z}
    ok &= l1 and l2 and l3 and l4 and l5

    # (C) context presentation over the split grammar
    G2 = dict(G)
    G2['S'] = [('A', 'C1'), ('A', 'C2'), ('P' + str(n), 'k1'), ('Q' + str(n), 'k2'),
               ('a1', 'R' + str(n)), ('a2', 'T' + str(n))]
    del G2['C']
    G2['C1'], G2['C2'] = [('k1',)], [('k2',)]
    Cx = {'S': [((), ())], 'A': [((), ('k1',)), ((), ('k2',))],
          'C1': [(('p' + str(n),), ())], 'C2': [(('q' + str(n),), ())]}
    for nm, tag, kk in (('P', 'p', 'k1'), ('Q', 'q', 'k2')):
        Cx[nm + str(n)] = [((), (kk,))]
        for i in range(n):
            Cx[nm + str(i)] = [((), tuple(tag + str(j) for j in range(i, n)) + (kk,))]
    for nm, tag, aa in (('R', 'r', 'a1'), ('T', 't', 'a2')):
        Cx[nm + str(n)] = [((aa,), ())]
        for i in range(n):
            Cx[nm + str(i)] = [((aa,) + tuple(tag + str(j) for j in range(n - 1, i - 1, -1)), ())]
    memo2 = {}
    c_lang = lang(G2, 'S', memo2) == J
    X = {B: closure_of_contexts(J, Cx[B]) for B in G2}
    c_spp = prefixed(G2, X) and X['S'] <= J and all(memo2[B] <= X[B] for B in G2)
    ell = max(len(p) + len(q) for B in Cx for (p, q) in Cx[B])
    N2, rho2 = len(G2), max(len(r) for B in G2 for r in G2[B])
    ok &= c_lang and c_spp

    # (I) context presentation over the inlined grammar G''_n (A inlined: S -> a1 C | a2 C | ...)
    G3 = dict(G)
    G3['S'] = [('a1', 'C'), ('a2', 'C'), ('P' + str(n), 'k1'), ('Q' + str(n), 'k2'),
               ('a1', 'R' + str(n)), ('a2', 'T' + str(n))]
    del G3['A']
    Cx3 = {B: Cx[B] for B in G3 if B in Cx}
    Cx3['C'] = [(('a1',), ()), (('a2',), ())]
    memo3 = {}
    i_lang = lang(G3, 'S', memo3) == J
    X3 = {B: closure_of_contexts(J, Cx3[B]) for B in G3}
    i_spp = prefixed(G3, X3) and X3['S'] <= J and all(memo3[B] <= X3[B] for B in G3)
    i_comp = X3['C'] == {('k1',), ('k2',), z}
    ell3 = max(len(p) + len(q) for B in Cx3 for (p, q) in Cx3[B])
    ok &= i_lang and i_spp and i_comp

    print(f"      (K') exact closures as in the proof: {exact}")
    print(f"n={n}: |J_n|={len(J)}  (K) L(G)=J {k_lang}, SPP {k_spp}: |N|={N} rho={rho} "
          f"kappa={kappa} product={rho*N*max(kappa,1)}")
    print(f"      (L) {l1} {l2} {l3} {l4} {l5}: same-grammar contexts need length >= {2**n}")
    print(f"      (C) split grammar: L(G')=J {c_lang}, SPP {c_spp}: |N|={N2} rho={rho2} "
          f"ell={ell} product={rho2*N2*max(ell,1)}")
    print(f"      (I) inlined grammar: L(G'')=J {i_lang}, SPP {i_spp}, X_C={{k1,k2,z}} {i_comp}: ell={ell3}")
    return ok


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    allok = all([check(n) for n in range(1, nmax + 1)])
    print('ALL OK' if allok else 'FAILURE')
    sys.exit(0 if allok else 1)


if __name__ == '__main__':
    main()
