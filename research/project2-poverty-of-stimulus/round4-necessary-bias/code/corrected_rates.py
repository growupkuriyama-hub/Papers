"""Precision-corrected rates (exploratory analysis of corpus_r4 output + manual_audit_r4.md).
Uncertainty: precision ~ Beta(k+0.5, n-k+0.5) (Jeffreys) for sampled cells; full-audit cells are exact.
Counts are treated as fixed (no cluster bootstrap here; see corpus_r4 for the session bootstrap of raw ratios).
Recall is NOT corrected (unknown)."""
import random, math
rng = random.Random(20261204)
N_POLAR, N_DECL, N_WHQ, N_ADULT = 57732, 142860, 33347, 549010
cells = {  # name: (auto count, genuine k, sample n)   full audit -> n == auto
    'POLAR_CX_AUX': (7, 1, 7), 'POLAR_CX_NOAUX': (101, 11, 40), 'DECL_CX_AUX': (85, 31, 40),
    'DECL_CX_NOAUX': (582, 35, 40), 'DECL_MMPOST': (146, 21, 40), 'WHQ_MMPOST': (112, 33, 40),
    'POLAR_MMPOST': (28, 8, 28), 'EXIST_MMPOST': (20, 13, 20), 'POLAR_ADV_a': (84, 24, 40)}
def draw(c):
    a, k, n = cells[c]
    if n == a:
        return k
    return a * rng.betavariate(k + .5, n - k + .5)
def q(xs):
    xs = sorted(xs); return xs[int(.025*len(xs))], xs[int(.5*len(xs))], xs[int(.975*len(xs))]
S = 20000
est = {c: q([draw(c) for _ in range(S)]) for c in cells}
for c, v in est.items():
    print(f"{c:16s} genuine ≈ {v[1]:7.1f}  [{v[0]:6.1f}, {v[2]:6.1f}]")
rn, ra, kap, lam = [], [], [], []
for _ in range(S):
    pcn, dcn, dca = draw('POLAR_CX_NOAUX'), draw('DECL_CX_NOAUX'), draw('DECL_CX_AUX')
    pca = 1
    rho_no = (pcn / N_POLAR) / (dcn / N_DECL)
    rho_a = (pca / N_POLAR) / (dca / N_DECL)
    rn.append(rho_no); ra.append(rho_a); kap.append(rho_a / rho_no)
    lam.append(dca * (N_POLAR / N_DECL) * rho_no)   # expected decisive polar Q if aux-containing subjects behave like other complex subjects
print("rho_noaux (polar vs decl, complex subjects without AUX):", [round(x, 3) for x in q(rn)])
print("rho_aux   (with observed decisive = 1):               ", [round(x, 4) for x in q(ra)])
print("kappa = rho_aux/rho_noaux (decisive = 1):              ", [round(x, 3) for x in q(kap)])
print("lambda = expected decisive polar Q under class-uniform rarity:", [round(x, 2) for x in q(lam)])
for k_obs in (1, 2):
    ps = []
    for l in lam:
        ps.append(sum(math.exp(-l) * l**j / math.factorial(j) for j in range(k_obs + 1)))
    print(f"P(X <= {k_obs} | lambda) median over uncertainty: {sorted(ps)[len(ps)//2]:.3f}  (2.5%..97.5%: {q(ps)[0]:.3f}..{q(ps)[2]:.3f})")
print("per 10,000 adult utterances: decisive polar Q %.3f; DECL head-vs-nearest agreement diagnostics %.2f; Q-frame agreement (WHQ+POLAR+EXIST) %.2f"
      % (1e4 * 1 / N_ADULT, 1e4 * est['DECL_MMPOST'][1] / N_ADULT,
         1e4 * (est['WHQ_MMPOST'][1] + est['POLAR_MMPOST'][1] + est['EXIST_MMPOST'][1]) / N_ADULT))
