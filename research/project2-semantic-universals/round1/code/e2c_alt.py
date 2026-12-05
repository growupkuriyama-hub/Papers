"""E2c [EXPLORATORY]: check Corollary C2(ii). Q_alt: threshold ceil(n/3) (n even), ceil(2n/3) (n odd).
Full two-count Bayes observer, n uniform on [N,2N]; plus ratio-continuum value with rho=1/2 on [1/3,2/3)."""
import json, sys, math
import numpy as np
from scipy.stats import norm
import quantifiers
from e2_weber import bayes_accuracy
from e2b_asymptotic import prior_range
quantifiers.Q["alt"] = lambda a, b: np.where((a + b) % 2 == 0, 3 * a >= (a + b), 3 * a >= 2 * (a + b))
def ratio_cont(sigma):
    s = sigma * math.sqrt(2); l = np.linspace(-14, 14, 280001); dl = l[1]-l[0]; p = 1/(1+np.exp(-l)); h = p*(1-p)
    rho = np.where(p < 1/3, 0.0, np.where(p < 2/3, 0.5, 1.0))
    k = norm.pdf(np.arange(-int(8*s/dl), int(8*s/dl)+1)*dl/s)/s*dl
    return float(np.minimum(np.convolve(h*rho, k, 'same'), np.convolve(h*(1-rho), k, 'same')).sum()*dl)
out = {}
for N in (20, 50, 100, 200):
    out[f"full|N={N}|sigma=0.15"] = round(1 - bayes_accuracy("alt", prior_range(N), 0.15, 0), 4)
for sg in (0.15, 0.05, 0.01):
    out[f"ratio-continuum-error|sigma={sg}"] = round(ratio_cont(sg), 4)
print(out); json.dump(out, open(sys.argv[1], "w"), indent=1)
