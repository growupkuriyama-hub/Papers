#!/usr/bin/env python3
"""Numeric table for small n: M_n (at least one mark) and X_n (exactly one mark).

Sizes of the explicit presentations are computed from their definitions
(Proposition prop:untyped-frames for F_n, Proposition prop:deletion-upper for
H_n, the grammar J_n of tools/check_culminative.py for X_n); lower bounds are
the proven ones.  Total length is as in Definition def:presentation.
For n <= 5 the totals for M_n are compared with the values printed by
tools/check_untyped_frames.py; for X_n they are recomputed by
tools/check_culminative.py (n <= 7).
Usage: python3 -I tools/table_small_n.py [N]   (default N = 8)
"""
import math
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_culminative as cc  # noqa: E402


def wlen(i):
    return 3 * 2 ** i - 2


def Fn_frames_total(n):
    prods = 2 + 9 * (n - 1) + sum(2 ** d * (3 * d + 3 + 1) for d in range(n))
    ctx = sum(2 * (n - k) + 1 for k in range(n)) + 1
    return prods + ctx


def Hn_prods_total(n):
    t = 2 + 5 * (n - 1) + 4          # (E_0,1), (E_i,1) for 1<=i<n, (E_1,zeta)
    t += (n - 1) * (3 * 5 + 2 * 4)   # (E_i,zeta), 2<=i<=n
    return t


def Hn_frames_total(n):
    ctx = (2 * n + 1) + 2 * sum(2 * (n - i) + 1 for i in range(1, n)) + 1
    return Hn_prods_total(n) + ctx


def Hn_exemplars_total(n):
    ker = sum(wlen(i) + 1 for i in range(n)) + sum(2 * i + 1 + 1 for i in range(1, n + 1))
    return Hn_prods_total(n) + ker


def Jn_totals(n):
    prods = 2 + 5 * (n - 1) + 4 * n + 2 * 5 * (n - 1)  # a; binary (E_i,0); unary (E_i,1); two binary (E_i,1)
    ker = sum(wlen(i) + 1 for i in range(n)) + sum(wlen(i - 1) + 2 + 1 for i in range(1, n + 1))
    # shortest contexts: (E_i,0) -> mark outside, inside {w*_{n-1}} : 3*2^(n-1) - wlen(i)
    #                    (E_i,1) -> unmarked rest of w*_n           : wlen(n) - wlen(i)
    #                    (E_n,1) -> (eps,eps)
    ctx0 = sum(3 * 2 ** (n - 1) - wlen(i) + 1 for i in range(n))
    ctx1 = sum(wlen(n) - wlen(i) + 1 for i in range(1, n)) + 1
    return prods + ker, prods + ctx0 + ctx1, max(3 * 2 ** (n - 1), 0), wlen(n) - wlen(1)


KNOWN = {  # from tools/check_untyped_frames.py: (F_n frames, H_n exemplars, typed H_n frames)
    2: (38, 51, 46), 3: (94, 98, 86), 4: (216, 159, 130), 5: (492, 246, 178)}


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    ok = True
    rows_M, rows_X = [], []
    for n in range(2, N + 1):
        r = 3 * 2 ** n - n - 5
        kap = max(wlen(n - 1), 2 * n + 1)
        row = dict(n=n, Fn_ell=2 * n, Fn_rho=3 * n, Fn_prods=2 ** n + 2 * n - 2,
                   Fn_total=Fn_frames_total(n), frame_total_lb=math.ceil(2 ** (n / 2)),
                   Hn_frames_total=Hn_frames_total(n), Hn_kappa=kap,
                   Hn_size=4 * 2 * n * kap, ex_size_lb=r,
                   Hn_ex_total=Hn_exemplars_total(n), ex_total_lb=math.ceil(2 * math.sqrt(r)))
        if n in KNOWN:
            ok &= (row['Fn_total'], row['Hn_ex_total'], row['Hn_frames_total']) == KNOWN[n]
        rows_M.append(row)
        tfkp, tfcp, kappa, ell = Jn_totals(n)
        rx = dict(n=n, minlen=3 * 2 ** (n - 1), kappa=kappa, ell=ell,
                  fkp_total=tfkp, fcp_total=tfcp)
        if n <= 7:
            good, d = cc.check(n)
            ok &= good and (d['tot_fkp'], d['tot_fcp'], d['kappa'], d['ell']) == (tfkp, tfcp, kappa, ell)
        rows_X.append(rx)

    print('M_n = L_n minus {w*_n}  (at least one mark)')
    print(f"{'n':>2} | {'F_n: ell rho prods':>20} | {'F_n total':>9} {'frame tot LB':>12} | "
          f"{'H_n s_U frames tot':>18} | {'ex size LB':>10} {'H_n ex size':>11} | {'ex tot LB':>9} {'H_n ex tot':>10}")
    for x in rows_M:
        print(f"{x['n']:>2} | {x['Fn_ell']:>6} {x['Fn_rho']:>5} {x['Fn_prods']:>7} | {x['Fn_total']:>9} "
              f"{x['frame_total_lb']:>12} | {x['Hn_frames_total']:>18} | {x['ex_size_lb']:>10} "
              f"{x['Hn_size']:>11} | {x['ex_total_lb']:>9} {x['Hn_ex_total']:>10}")
    print()
    print('X_n (exactly one mark): every frame presentation has rho+ell >= 3*2^(n-1),')
    print('every exemplar presentation kappa >= 3*2^(n-1); J_n: |N|=2n, rho=4')
    print(f"{'n':>2} | {'LB 3*2^(n-1)':>12} | {'J_n kappa':>9} {'J_n ell':>8} | {'J_n ex tot':>10} {'J_n frame tot':>13}")
    for x in rows_X:
        print(f"{x['n']:>2} | {x['minlen']:>12} | {x['kappa']:>9} {x['ell']:>8} | "
              f"{x['fkp_total']:>10} {x['fcp_total']:>13}")
    print('ALL OK' if ok else 'MISMATCH')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
