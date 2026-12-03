"""Critical bias b*(delta) for the (A,B)-learner of Theorem E / Corollary E2.

b* is the least prior log-odds (nats) for H over C such that the MAP learner,
in a world whose polar questions have complex subjects at rate rho_Q, outputs
"restriction" before its first direct example with probability <= delta.
Exact: b* = Phi_{A,B}(n_delta - 1) where n_delta = ceil(log(1/delta)/(-log(1-rho_Q)))
(the learner must not switch at any m <= n_delta - 1; Phi is increasing).
We also print the two closed-form bounds of Corollary E2.

All rate values are ILLUSTRATIVE placeholders unless stated: rho_Q = 5e-4 uses the
Legate & Yang (2002) complex-subject wh-question rate (0.045%-0.068% of questions)
as a proxy; rho_D (declarative complex-subject rate) has NOT been measured here.
"""
import math


def phi(A, B, m):
    return sum(math.log1p(A / (B + j)) for j in range(m))


def phi_fast(A, B, m):
    lg = math.lgamma
    return -(lg(B + m) + lg(A + B) - lg(B) - lg(A + B + m))


def main():
    delta = 0.05
    print(f"delta={delta}")
    for rhoQ in [5e-4, 1e-4, 1e-3]:
        n = math.ceil(math.log(1 / delta) / -math.log1p(-rhoQ))
        print(f"\nrho_Q={rhoQ}: n_delta={n}")
        rows = [("untied a=b=1", 1.0, 1.0),
                ("untied a=0.5,b=1", 0.5, 1.0)]
        for rhoD in [5e-4, 2e-3, 1e-2]:
            for mD in [1e4, 1e5]:
                rows.append((f"tied rhoD={rhoD} mD={int(mD)}", 1 + rhoD * mD, 1 + (1 - rhoD) * mD))
        for kappa in [10, 100, 1000]:
            rows.append((f"centred kappa={kappa} rhoD=2e-3", kappa * 2e-3, kappa * (1 - 2e-3)))
        for name, A, B in rows:
            exact = phi_fast(A, B, n - 1)
            lo = A * math.log1p((n - 1) / (A + B))
            hi = A * math.log1p((n - 2) / B) + A / B
            print(f"  {name:34s} A={A:9.3f} B={B:10.1f}  b*={exact:8.3f} nats "
                  f"({exact / math.log(2):7.2f} bits)  bounds=[{lo:.3f},{hi:.3f}]")
    # sanity: exact sum vs lgamma form
    assert abs(phi(3.0, 50.0, 400) - phi_fast(3.0, 50.0, 400)) < 1e-8
    print("\nidentity check passed")


if __name__ == '__main__':
    main()
