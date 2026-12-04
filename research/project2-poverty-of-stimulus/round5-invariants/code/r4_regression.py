"""Round 5 regression tests of Round 4 Theorems U2 and R (exact arithmetic where possible)."""
import math
from fractions import Fraction
from math import lgamma, log, comb

def nll(counts):
    n = sum(counts)
    return -sum(c * math.log(c / n) for c in counts if c)

print("== U2 counterexample (Round 5 brief, sec. 2.1)")
# 98 simple DECL (49 sg 'is', 49 pl 'are'); Q: 'is the key here ?' (fn=s, ln=s), 'are the keys of the cup here ?' (fn=p, ln=s)
n = 100
cells_fn = {('DECL', 's'): [49, 0], ('DECL', 'p'): [0, 49], ('Q', 's'): [1, 0], ('Q', 'p'): [0, 1]}
cells_ln = {('DECL', 's'): [49, 0], ('DECL', 'p'): [0, 49], ('Q', 's'): [1, 1]}
def L(cells, struct=log(5)):
    return sum(nll(c) for c in cells.values()) + 0.5 * len(cells) * 1 * log(n) + struct
d = L(cells_ln) - L(cells_fn)
print(f"  observed-cell BIC: L(ln)-L(fn) = {d:.4f}  (= 2 ln 2 - 0.5 ln 100 = {2*log(2)-0.5*log(100):.4f})  -> ln preferred: {d < 0}")
fixed = lambda cells: sum(nll(c) for c in cells.values()) + 0.5 * 4 * log(n) + log(5)   # all 4 (group,value) cells counted
print(f"  fixed-cell BIC (4 cells for both): L(ln)-L(fn) = {fixed(cells_ln) - fixed(cells_fn):.4f}  -> fn preferred")
# anchored version: add one simple plural Q 'are the keys here ?' -> both readouts observe both values in Q
cells_fn2 = {('DECL', 's'): [49, 0], ('DECL', 'p'): [0, 49], ('Q', 's'): [1, 0], ('Q', 'p'): [0, 2]}
cells_ln2 = {('DECL', 's'): [49, 0], ('DECL', 'p'): [0, 49], ('Q', 's'): [1, 1], ('Q', 'p'): [0, 1]}
n = 101
print(f"  anchored (one more simple plural Q): L(ln)-L(fn) = {L(cells_ln2) - L(cells_fn2):.4f} = sum n_c H(p_c) = {nll([1,1]):.4f}")

print("\n== Theorem R: exact split gain, k=0 and k>0")
def gamma(n1, n2):   # n1, n2: count vectors over frames
    p = [a + b for a, b in zip(n1, n2)]
    def kl(v):
        tv, tp = sum(v), sum(p)
        return sum(a * math.log((a / tv) / (b / tp)) for a, b in zip(v, p) if a)
    return kl(n1) + kl(n2)
# lambda small but Gamma large: subclass differs in a non-diagnostic frame
n1, n2 = [0, 50, 0], [10, 10, 980]     # frames (Q, DECL, OBJ); subclass never in Q (k=0) and never in OBJ
lam = 50 * 10 / 1050
print(f"  lambda = {lam:.3f}, Gamma = {gamma(n1, n2):.3f}, -n1 ln(1-p(Q)) = {-50*math.log(1-10/1050):.3f}  (Gamma >> lambda)")
n1, n2 = [1, 66, 0], [28, 508, 0]
print(f"  corpus two-frame (k=1): Gamma = {gamma(n1, n2):.3f};  k=0: {gamma([0, 66, 0], n2):.3f}")

print("\n== exact Bayesian and NML comparisons for the corpus split (two frames: DECL, POLAR)")
def log_beta_binom(k, n, a=1.0, b=1.0):   # log marginal likelihood of a specific sequence with k successes
    return lgamma(k + a) + lgamma(n - k + b) - lgamma(n + a + b) - (lgamma(a) + lgamma(b) - lgamma(a + b))
def log_nml(k, n):
    def ll(kk, nn):
        r = 0.0
        if kk: r += kk * log(kk / nn)
        if nn - kk: r += (nn - kk) * log((nn - kk) / nn)
        return r
    C = sum(comb(n, j) * math.exp(ll(j, n)) for j in range(n + 1))
    return ll(k, n) - log(C)
for (ka, na, kn, nn) in [(1, 67, 28, 536), (0, 66, 28, 536), (1, 67, 28 * 0.6, 536)]:
    kn = int(round(kn))
    for name, f in (("Beta(1,1) marginal", log_beta_binom), ("Beta(.5,.5) marginal", lambda k, n: log_beta_binom(k, n, .5, .5)), ("NML", log_nml)):
        split = f(ka, na) + f(kn, nn)
        merged = f(ka + kn, na + nn)
        print(f"  k_aux={ka}/{na}, k_noaux={kn}/{nn}  {name:20s} log BF(split vs merged) = {split - merged:+.3f}  (structural cost of the feature not included)")
