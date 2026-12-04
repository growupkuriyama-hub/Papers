"""Theorem R evaluated on the precision-corrected CHILDES cells (exploratory; see 08 and 09).
Two frames (DECL subject, POLAR subject); class 'complex subject' split by 'contains AUX'."""
import math, random
def kl_gain(n1q, n1d, n2q, n2d):
    n1, n2 = n1q + n1d, n2q + n2d
    q = (n1q + n2q) / (n1 + n2)
    def kl(a, n):
        p = a / n
        t = 0.0
        if p > 0: t += p * math.log(p / q)
        if p < 1: t += (1 - p) * math.log((1 - p) / (1 - q))
        return n * t
    return kl(n1q, n1) + kl(n2q, n2)
rng = random.Random(20261204)
def beta(k, n): return rng.betavariate(k + .5, n - k + .5)
rows = []
for _ in range(20000):
    d_ax = 85 * beta(31, 40); d_no = 582 * beta(35, 40); q_no = 101 * beta(11, 40)
    rows.append((kl_gain(1, d_ax, q_no, d_no), kl_gain(0, d_ax, q_no, d_no), d_ax + d_no + q_no + 1))
def qq(xs): xs = sorted(xs); return [round(xs[int(f * len(xs))], 2) for f in (.025, .5, .975)]
print("likelihood gain of splitting complex subjects by 'contains AUX' (nats), observed decisive k=1:", qq([r[0] for r in rows]))
print("same if the one decisive question had not been observed (k=0):                          ", qq([r[1] for r in rows]))
print("BIC cost of the split: 0.5*ln(N) + ln|F| with |F|=5:", qq([0.5 * math.log(r[2]) + math.log(5) for r in rows]))
print("point values: gain(k=1)=%.2f gain(k=0)=%.2f" % (kl_gain(1, 65.9, 27.8, 509.3), kl_gain(0, 65.9, 27.8, 509.3)))
