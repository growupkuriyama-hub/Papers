"""E2 — Bayes-optimal verification under Weber-noisy numerosity (pre-registered in 09).

Observation model W(sigma, s): a count k with k <= s (and always k = 0) is perceived exactly;
a count k > s is perceived as log k + sigma*Z.  The two counts a = |A∩B| and b = |A\\B| are
perceived independently.  The verifier is Bayes-optimal for the given scene prior, so the
reported accuracy is an upper bound for any verifier under the model.

Also: continuum check of the boundary law (H2) for the ratio observer.
"""
import json, sys, platform
import numpy as np
from scipy.stats import norm
from quantifiers import Q, BOUNDARIES, truth

def scene_prior(kind):
    pts = []
    if kind == "P-small":
        ns = range(1, 9)
    elif kind == "P-large":
        ns = range(20, 41)
    else:
        raise ValueError(kind)
    ns = list(ns)
    for n in ns:
        for a in range(n + 1):
            pts.append((a, n - a, 1.0 / (len(ns) * (n + 1))))
    return pts

def bayes_accuracy(name, prior, sigma, s):
    A = np.array([p[0] for p in prior]); B = np.array([p[1] for p in prior]); W = np.array([p[2] for p in prior])
    T = truth(name, A, B)
    K = int(max(A.max(), B.max()))
    noisy_counts = np.arange(max(s, 0) + 1, K + 1)
    noisy_counts = noisy_counts[noisy_counts >= 1]
    exact = lambda k: (k <= s) | (k == 0)
    err = 0.0
    if len(noisy_counts):
        lo = np.log(noisy_counts.min()) - 8 * sigma; hi = np.log(noisy_counts.max()) + 8 * sigma
        step = sigma / 25.0
        y = np.arange(lo, hi + step, step)
        # phi[k_index, grid]
        Phi = norm.pdf((y[None, :] - np.log(noisy_counts)[:, None]) / sigma) / sigma
        idx = {int(k): i for i, k in enumerate(noisy_counts)}
    # (E,E): no error. Group by categories.
    for q in (True, False):
        pass
    # (N,N)
    if len(noisy_counts):
        nk = len(noisy_counts)
        M1 = np.zeros((nk, nk)); M0 = np.zeros((nk, nk))
        for a, b, w, t in zip(A, B, W, T):
            if not exact(a) and not exact(b):
                (M1 if t else M0)[idx[a], idx[b]] += w
        F1 = Phi.T @ M1 @ Phi; F0 = Phi.T @ M0 @ Phi
        err += np.minimum(F1, F0).sum() * step * step
        # (E,N) and (N,E)
        for side in (0, 1):
            groups = {}
            for a, b, w, t in zip(A, B, W, T):
                ex, no = (a, b) if side == 0 else (b, a)
                if exact(ex) and not exact(no):
                    g = groups.setdefault(int(ex), [np.zeros(nk), np.zeros(nk)])
                    g[0 if t else 1][idx[int(no)]] += w
            for k, (v1, v0) in groups.items():
                f1 = v1 @ Phi; f0 = v0 @ Phi
                err += np.minimum(f1, f0).sum() * step
    return 1.0 - err

def continuum_error(bounds, sigma, density=None):
    """Bayes error for p ~ g (default uniform), observation logit(p) + N(0, 2 sigma^2), target 1_S
    with S = union of intervals determined by alternating boundaries (we only need |boundaries|)."""
    s = sigma * np.sqrt(2.0)
    l = np.linspace(-14, 14, 280001); dl = l[1] - l[0]
    p = 1 / (1 + np.exp(-l))
    g = np.ones_like(p) if density is None else density(p)
    h = g * p * (1 - p)
    lb = [np.log(b / (1 - b)) for b in bounds]
    side = np.zeros_like(l, dtype=int)
    for x in lb:
        side += (l > x)
    lab = (side % 2 == 1)  # label flips at each boundary; orientation irrelevant for the error
    k = norm.pdf(np.arange(-int(8 * s / dl), int(8 * s / dl) + 1) * dl / s) / s * dl
    F1 = np.convolve(h * lab, k, mode="same"); F0 = np.convolve(h * (~lab), k, mode="same")
    return float(np.minimum(F1, F0).sum() * dl)

def boundary_law(bounds, sigma):
    return 2 * sigma / np.sqrt(np.pi) * sum(b * (1 - b) for b in bounds)

if __name__ == "__main__":
    out = {"env": {"python": platform.python_version(), "numpy": np.__version__}}
    sigmas = [0.10, 0.15, 0.20, 0.30]
    names = list(Q.keys())
    res = {}
    for kind in ("P-small", "P-large"):
        prior = scene_prior(kind)
        for s_sub in (0, 4):
            for sg in sigmas:
                for nm in names:
                    res[f"{kind}|s={s_sub}|sigma={sg}|{nm}"] = round(bayes_accuracy(nm, prior, sg, s_sub), 4)
    out["bayes_accuracy"] = res
    # H2 continuum check
    h2 = {}
    for nm in ("most", "third", "center", "edge"):
        for sg in (0.02, 0.05, 0.10, 0.20):
            ce = continuum_error(BOUNDARIES[nm], sg); bl = boundary_law(BOUNDARIES[nm], sg)
            h2[f"{nm}|sigma={sg}"] = {"numeric": round(ce, 5), "law": round(bl, 5), "rel_dev": round(abs(ce - bl) / bl, 4)}
    out["H2_continuum"] = h2
    json.dump(out, open(sys.argv[1] if len(sys.argv) > 1 else "e2_results.json", "w"), indent=1)
    # concise printout
    for kind in ("P-small", "P-large"):
        for s_sub in (0, 4):
            print(f"== {kind}, subitizing s={s_sub}")
            print("quantifier".ljust(17) + "".join(f"σ={sg:<6}" for sg in sigmas))
            for nm in names:
                print(nm.ljust(17) + "".join(f"{res[f'{kind}|s={s_sub}|sigma={sg}|{nm}']:<8.3f}" for sg in sigmas))
    print("== H2 continuum (numeric vs law)")
    for k, v in h2.items():
        print(k, v)
