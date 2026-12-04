#!/usr/bin/env python3
"""Recheck of the old candidate C toy (two orders with prob 1-f, f; each NP independently carries an
unambiguous role marker with prob m; listener guesses the more probable order when no marker).
Exhaustive over the 4 marker events and 2 orders: error(f,m) vs closed form (1-m)^2 min(f,1-f)."""
import itertools
def err_enum(f, m):
    e = 0.0
    for order, po in ((0, 1-f), (1, f)):
        for m1, m2 in itertools.product((0, 1), repeat=2):
            pm = (m if m1 else 1-m) * (m if m2 else 1-m)
            if m1 or m2: continue                       # some marker -> roles known
            guess = 0 if (1-f) >= f else 1
            if guess != order: e += po*pm
    return e
bad = 0
for f in [i/20 for i in range(21)]:
    for m in [j/20 for j in range(21)]:
        if abs(err_enum(f, m) - (1-m)**2*min(f, 1-f)) > 1e-12: bad += 1
print('grid points with mismatch:', bad, '(of 441)')
