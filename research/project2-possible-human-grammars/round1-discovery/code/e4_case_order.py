#!/usr/bin/env python3
"""E4 (Candidate C toy): two arguments, roles (Agent, Patient), transitive clause.
Order: AVP with prob 1-f, PVA with prob f (order entropy h(f)).
Marking: each NP independently carries an unambiguous role marker with prob m (marking rate).
Listener: if any marker present -> roles known; else guess the more probable order.
Error e(f,m) = (1-m)^2 * min(f,1-f).
Compare with the Fano-type lower bound on the information the marking must carry.
Purpose: check whether the 'achievable region' is anything beyond a closed-form / Fano restatement.
"""
import math
def h(p): return 0.0 if p in (0,1) else -p*math.log2(p)-(1-p)*math.log2(1-p)
def err(f, m): return (1-m)**2*min(f, 1-f)
def min_m(f, eps):
    q = min(f, 1-f)
    if q <= eps: return 0.0
    return 1 - math.sqrt(eps/q)
print("f    h(f)   eps    min marking rate m*   I_needed>= h(f)-h(eps) (Fano, binary)")
for f in [0.0, 0.05, 0.1, 0.2, 0.3, 0.5]:
    for eps in [0.01, 0.05]:
        m = min_m(f, eps)
        # info about role assignment carried by markers (bits): P(at least one marker) * h(f) upper-bounds it
        carried = (1-(1-m)**2)*h(f)
        print(f"{f:.2f} {h(f):.3f}  {eps:.2f}   {m:.3f}   carried={carried:.3f} >= fano={max(0,h(f)-h(eps)):.3f}: {carried >= max(0,h(f)-h(eps))-1e-9}")
