#!/usr/bin/env python3
"""Finite checks for the tagged deletion family M#_n (direction 2, 2026-12-02).

Alphabet: a, [ ] (binary constructor), { } (mark), and two tag letters # and $.
    M#_n = M_n  ∪  { t_i x : 1<=i<=n, x a marked term of depth i }
                ∪  { t'_i w*_i : 0<=i<=n-1 },
    t_i = # a^i #,   t'_i = $ a^i $.

Grammar G#_n (untyped): the nonterminals of H_n, i.e. (E_i,1) for 0<=i<=n-1 and
(E_i,Z) for 1<=i<=n with the productions of H_n, plus a new initial S with
    S -> (E_n,Z) | t_i (E_i,Z) (1<=i<=n) | t'_i (E_i,1) (0<=i<=n-1).
Contexts: (t_i, λ) for (E_i,Z), (t'_i, λ) for (E_i,1), (λ,λ) for S.

Checks (exact; the languages are finite):
  (A) L(G#_n) = M#_n.
  (B) Strong 1-FCP: {c_A}^{<|} = L(G#_n, A) relative to M#_n, for every A.
  (C) Condition (*): S = {R' : R'T in M#_n, R'T° not in M#_n} = {R, t_n R};
      every member other than R starts with a letter different from R[0].
  (D) Localized capture, directly: for z = RT, every occurrence x inside R with
      nonempty left context p (z = p x q) and every e with p e q in M#_n:
      p e q' in M#_n  <=>  e != x,  where q' is q with the suffix T replaced by T°.
  (E) Sizes: total length and product size of the context presentation, |R|.
Usage: python3 -I check_tagged_family.py [nmax]
"""
import sys


def levels(n):
    E = [{'a'}]
    for i in range(1, n + 1):
        prev = E[-1]
        E.append({'[' + x + y + ']' for x in prev for y in prev} |
                 {'{' + x + '}' for x in prev})
    return E


def wstar(i):
    w = 'a'
    for _ in range(i):
        w = '[' + w + w + ']'
    return w


def marked(w):
    return '{' in w


def t(i):
    return '#' + 'a' * i + '#'


def tp(i):
    return '$' + 'a' * i + '$'


def grammar(n):
    """Productions as dict: nonterminal -> list of right-hand sides (tuples of
    symbols; nonterminals are tuples, terminals are 1-char strings)."""
    P = {}
    one = lambda i: ('E', i, '1')
    zet = lambda i: ('E', i, 'Z')
    P[one(0)] = [('a',)]
    for i in range(1, n):
        P[one(i)] = [('[', one(i - 1), one(i - 1), ']')]
    for i in range(1, n + 1):
        rhs = []
        kids = [one(i - 1)] + ([zet(i - 1)] if i - 1 >= 1 else [])
        for x in kids:
            for y in kids:
                if x[2] == '1' and y[2] == '1':
                    continue
                rhs.append(('[', x, y, ']'))
        for x in kids:
            rhs.append(('{', x, '}'))
        P[zet(i)] = rhs
    S = ('S',)
    P[S] = [(zet(n),)]
    for i in range(1, n + 1):
        P[S].append(tuple(t(i)) + (zet(i),))
    for i in range(0, n):
        P[S].append(tuple(tp(i)) + (one(i),))
    return P, S


def languages(P):
    """L(G,A) for every A (grammar is acyclic)."""
    memo = {}

    def lang(A):
        if A in memo:
            return memo[A]
        out = set()
        for rhs in P[A]:
            parts = {''}
            for s in rhs:
                if isinstance(s, tuple):
                    parts = {p + y for p in parts for y in lang(s)}
                else:
                    parts = {p + s for p in parts}
            out |= parts
        memo[A] = out
        return out

    for A in P:
        lang(A)
    return memo


def ctx_closure(L, c):
    p, q = c
    return {m[len(p):len(m) - len(q)] for m in L
            if len(m) >= len(p) + len(q) and m.startswith(p) and m.endswith(q)}


def check(n):
    E = levels(n)
    Mn = {w for w in E[n] if marked(w)}
    Lsharp = set(Mn)
    for i in range(1, n + 1):
        Lsharp |= {t(i) + x for x in E[i] if marked(x)}
    for i in range(0, n):
        Lsharp.add(tp(i) + wstar(i))

    P, S = grammar(n)
    LG = languages(P)
    ok = True

    # (A)
    a_ok = LG[S] == Lsharp
    ok &= a_ok

    # (B)
    ctx = {S: ('', '')}
    for i in range(1, n + 1):
        ctx[('E', i, 'Z')] = (t(i), '')
    for i in range(0, n):
        ctx[('E', i, '1')] = (tp(i), '')
    b_ok = all(ctx_closure(Lsharp, ctx[A]) == LG[A] for A in P)
    ok &= b_ok

    # (C)
    T = '{a}' + ']' * (n - 1)
    To = '[aa]' + ']' * (n - 1)
    w = wstar(n)
    assert w.endswith(To)
    R = w[:len(w) - len(To)]
    Sset = {m[:len(m) - len(T)] for m in Lsharp if m.endswith(T)}
    Sset = {r for r in Sset if r + To not in Lsharp}
    c_ok = (Sset == {R, t(n) + R}) and all(r == R or r == '' or r[0] != R[0] for r in Sset)
    ok &= c_ok

    # (D)
    z = R + T
    assert z in Lsharp
    d_cnt = 0
    d_ok = True
    byctx = {}
    for i in range(1, len(R) + 1):          # p = z[:i] nonempty
        for j in range(i + 1, len(R) + 1):  # x = z[i:j] inside R
            p, x, q = z[:i], z[i:j], z[j:]
            q0 = q[:len(q) - len(T)]
            qo = q0 + To
            for e in ctx_closure(Lsharp, (p, q)):
                d_cnt += 1
                if ((p + e + qo) in Lsharp) != (e != x):
                    d_ok = False
    ok &= d_ok

    # (E)
    prods = sum(len(rhs) + 1 for A in P for rhs in P[A])
    ctxs = sum(len(c[0]) + len(c[1]) + 1 for c in ctx.values())
    rho = max(len(rhs) for A in P for rhs in P[A])
    ell = max(len(c[0]) + len(c[1]) for c in ctx.values())
    print(f"n={n}: |M#_n|={len(Lsharp)}  (A) {a_ok}  (B) {b_ok}  (C) {c_ok} "
          f"|S|={len(Sset)}  (D) {d_ok} ({d_cnt} triples)")
    print(f"      context presentation: |N|={len(P)} rho={rho} ell={ell} "
          f"product={rho*len(P)*max(ell,1)} total length={prods+ctxs} "
          f"(productions {prods}, contexts {ctxs});  |R|={len(R)} = 3*2^n-n-5: "
          f"{len(R) == 3*2**n-n-5}")
    return ok


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    allok = all([check(n) for n in range(2, nmax + 1)])
    print("ALL OK" if allok else "FAILURE")
    sys.exit(0 if allok else 1)


if __name__ == '__main__':
    main()
