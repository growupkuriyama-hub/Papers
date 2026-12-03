"""Numerical checks for the absence-penalty exchange law (Theorem E).

Model (construction-level sufficient statistics):
  declaratives: m_D items, k_D with a complex (aux-containing) subject
  questions:    m_Q items, k_Q = 0 with a complex subject
Hypotheses:
  C   : question subjects can never be complex (theta_Q = 0)
  H_k : question subject complexity theta_Q ~ Beta(k*rho, k*(1-rho)), i.e.
        centred on the declarative rate rho with concentration kappa = k.
        kappa -> infinity is the tied model (theta_Q = theta_D),
        small kappa is the untied model with alpha = kappa*rho.
  H_T : tied, theta_Q = theta_D ~ Beta(a, b) jointly with declaratives.
Penalty Phi = -log [P(data | H) / P(data | C)]  (nats), for k_Q = 0.

Checks:
 1. Exact finite-sum identity  Phi_T = sum_{j<m_Q} log(1 + a'/(b'+j)),
    a' = a + k_D, b' = b + m_D - k_D   (against lgamma).
 2. Two-sided bounds of Theorem E(ii).
 3. Monotonicity of Phi_T in k_D (more indirect evidence => larger penalty).
 4. Centred-Beta interpolation Phi_kappa(m) vs  kappa*rho*log(1 + m/kappa).
 5. Recovery times m*(b): untied ~ exp(b/alpha), tied ~ b/rho.
 6. Monte Carlo: probability that a tied learner is misled in a world where
    theta_Q < theta_D (usage mismatch), vs an untied learner.
"""
import math
import random
import sys

lg = math.lgamma


def logB(x, y):
    return lg(x) + lg(y) - lg(x + y)


def phi_tied_exact(a, b, kD, mD, mQ):
    ap, bp = a + kD, b + mD - kD
    return -(logB(ap, bp + mQ) - logB(ap, bp))


def phi_tied_sum(a, b, kD, mD, mQ):
    ap, bp = a + kD, b + mD - kD
    return sum(math.log1p(ap / (bp + j)) for j in range(mQ))


def phi_tied_bounds(a, b, kD, mD, mQ):
    ap, bp = a + kD, b + mD - kD
    lo = ap * math.log((ap + bp + mQ) / (ap + bp))
    hi = ap * (1.0 / bp + math.log((bp + mQ - 1) / bp)) if mQ >= 1 else 0.0
    return lo, hi


def phi_centered(kappa, rho, mQ):
    a, b = kappa * rho, kappa * (1 - rho)
    return -(logB(a, b + mQ) - logB(a, b))


def phi_untied(alpha, beta, mQ):
    return -(logB(alpha, beta + mQ) - logB(alpha, beta))


def recovery(fun, bnats, mmax=10 ** 12):
    """smallest m with fun(m) > bnats (fun increasing), by doubling + bisection"""
    lo, hi = 0, 1
    while fun(hi) <= bnats:
        lo, hi = hi, hi * 2
        if hi > mmax:
            return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if fun(mid) > bnats:
            hi = mid
        else:
            lo = mid
    return hi


def main():
    ok = True
    print("== 1/2. exact identity and bounds (tied) ==")
    for (a, b, kD, mD, mQ) in [(1, 1, 0, 10, 5), (1, 1, 3, 100, 50), (0.5, 2, 20, 10000, 3000),
                               (1, 1, 10, 10000, 100000), (2, 3, 1, 50, 1)]:
        e = phi_tied_exact(a, b, kD, mD, mQ)
        s = phi_tied_sum(a, b, kD, mD, mQ)
        lo, hi = phi_tied_bounds(a, b, kD, mD, mQ)
        c = abs(e - s) < 1e-7 * max(1, abs(e)) and lo - 1e-9 <= e <= hi + 1e-9
        ok &= c
        print(f"a={a} b={b} kD={kD} mD={mD} mQ={mQ}: exact={e:.6f} sum={s:.6f} lo={lo:.6f} hi={hi:.6f} ok={c}")

    print("== 3. monotone in k_D (mD=10000, mQ=2000, a=b=1) ==")
    prev = -1
    for kD in [0, 1, 5, 10, 50, 100, 500]:
        v = phi_tied_exact(1, 1, kD, 10000, 2000)
        ok &= v > prev
        prev = v
        print(f"kD={kD}: Phi_T={v:.4f}  (approx (1+kD)*log(1+mQ/mD)={(1 + kD) * math.log(1 + 2000 / 10002):.4f})")

    print("== 4. centred Beta interpolation ==")
    for kappa in [10, 1000, 10 ** 5]:
        for rho in [1e-3, 1e-2]:
            for mQ in [10, 1000, 10 ** 5, 10 ** 7]:
                e = phi_centered(kappa, rho, mQ)
                ap = kappa * rho * math.log1p(mQ / kappa)
                print(f"kappa={kappa} rho={rho} mQ={mQ}: Phi={e:.4f} approx={ap:.4f} ratio={e / ap if ap > 0 else float('nan'):.4f}")

    print("== 5. recovery times vs unified formula m* ~ K(exp(b/A)-1) ==")
    for bn in [5, 10, 20, 40]:
        mu = recovery(lambda m: phi_untied(1, 1, m), bn)
        mt = recovery(lambda m: phi_tied_exact(1, 1, 10, 10000, m), bn)
        fu = 2 * (math.exp(bn / 1) - 1)
        ft = 10002 * (math.exp(bn / 11) - 1)
        print(f"b={bn}: untied A=1,K=2: m*={mu} formula={fu:.4g} | tied A=11,K=10002: m*={mt} formula={ft:.4g}")

    print("== 6. P(misled before first direct example) = (1-rho_Q)^{m*}: exact vs Monte Carlo ==")
    random.seed(20261204)
    rhoQ = 5e-5
    for (name, fun) in [("untied(a=b=1)", lambda m: phi_untied(1, 1, m)),
                        ("tied(kD=10,mD=1e4)", lambda m: phi_tied_exact(1, 1, 10, 10000, m)),
                        ("centred(kappa=1e3,rho=1e-2)", lambda m: phi_centered(1000, 1e-2, m))]:
        for bn in [6.0, 9.0, 12.0]:
            ms = recovery(fun, bn)
            exact = (1 - rhoQ) ** ms
            trials, hit = 4000, 0
            for _ in range(trials):
                # geometric waiting time for first direct example
                u = random.random()
                first = int(math.log(u) / math.log1p(-rhoQ)) + 1
                if first > ms:
                    hit += 1
            print(f"{name} b={bn}: m*={ms} exact P={exact:.4f} MC={hit / trials:.4f} "
                  f"critical b*(delta=1/e)=A ln(1+1/(K rho_Q))")
    # critical bias b* = A ln(1 + 1/(K rho_Q)) for the three learners
    for (name, A, K) in [("untied", 1, 2), ("tied", 11, 10002), ("centred", 10, 1000)]:
        print(f"{name}: b*(1/e) = {A * math.log1p(1 / (K * rhoQ)):.3f} nats ; "
              f"tied limit rho_D/rho_Q = {(11 / 10002) / rhoQ:.3f}")

    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


def poisson(lam):
    L = math.exp(-lam)
    k, p = 0, 1.0
    while True:
        p *= random.random()
        if p <= L:
            return k
        k += 1


if __name__ == '__main__':
    sys.exit(main())
