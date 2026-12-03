#!/usr/bin/env python3
"""Finite checks for the deletion of all terms with fewer than two marks (2026-12-03).

Alphabet: a, [ ] (binary constructor), { } (mark).  L_n = L(G_n, E_n);
    L2_n = { w in L_n : w contains at least two marks }.
Capture data (Proposition prop:two-marks):
    x  = [{a}{a}],  x° = [{a}[aa]],  T = x ]^(n-2),  T° = x° ]^(n-2),
    w*_n = R w*_2 ]^(n-2),  |R| = 3*2^n - n - 10.
Checks (exact; the languages are finite):
  (A) the exception set {R' : R'T in L2_n, R'T° not in L2_n} is exactly {R};
  (B) |R| = 3*2^n - n - 10;
  (C) the size data of the t-typed presentation of Remark 6.2 restricted by
      Proposition 6.1 (contexts of length <= 2n+1, |S#| = 4): the nonterminal
      and production counts are O(n) and the total length is O(n^2), printed.
Usage: python3 -I check_two_marks.py [nmax]   (default 4)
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


def check(n):
    L = levels(n)[n]
    L2 = {w for w in L if w.count('{') >= 2}
    x, xo = '[{a}{a}]', '[{a}[aa]]'
    T, To = x + ']' * (n - 2), xo + ']' * (n - 2)
    ws = wstar(n)
    tail = wstar(2) + ']' * (n - 2)
    assert ws.endswith(tail)
    R = ws[:len(ws) - len(tail)]
    exc = {w[:-len(T)] for w in L2 if w.endswith(T) and (w[:-len(T)] + To) not in L2}
    okA = exc == {R}
    okB = len(R) == 3 * 2 ** n - n - 10
    # (C) sizes: G_n has nonterminals E_0..E_n (S_0 removed, E_n initial);
    # each refined nonterminal (E_i, mu), mu in S# (4 elements), keeps the context
    # of E_i; a production with m nonterminal children has at most 4^m refinements.
    n_nt = 4 * (n + 1)
    prods = 4 * 1 + sum(4 ** 2 + 4 for _ in range(1, n + 1))  # E_0 -> a ; binary and unary
    ctx_len = [2 * (n - i) for i in range(0, n - 1)] + [len('[') + len('{' * (n - 1) + 'a' + '}' * (n - 1) + ']')]
    total = sum(1 + 1 for _ in range(4)) + sum((4 ** 2) * (4 + 1) + 4 * (3 + 1) for _ in range(1, n + 1)) \
        + 4 * sum(l + 1 for l in ctx_len) + 4 * 1
    print(f"n={n}: |L_n|={len(L)}, |L2_n|={len(L2)}, exceptions={len(exc)}, |R|={len(R)} "
          f"(formula {3 * 2 ** n - n - 10}), A={okA}, B={okB}; "
          f"t-typed presentation: <= {n_nt} nonterminals, <= {prods} productions, "
          f"max context length {max(ctx_len)} (<= 2n+1: {max(ctx_len) <= 2 * n + 1}), "
          f"total length <= {total}")
    return okA and okB and max(ctx_len) <= 2 * n + 1


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    ok = all(check(n) for n in range(3, nmax + 1))
    print("ALL PASS" if ok else "FAILURE")
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
