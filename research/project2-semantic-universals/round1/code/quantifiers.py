"""Quantifier definitions on the CQE number triangle (a = |A∩B|, b = |A\\B|, n = a+b).

Used only for results that are explicitly about the CQE layer (Omega_2); see 03 §4.
"""
import numpy as np

def _n(a, b):
    return a + b

Q = {
    "some":            lambda a, b: a >= 1,
    "all":             lambda a, b: b == 0,
    "no":              lambda a, b: a == 0,
    "not-all":         lambda a, b: b >= 1,
    "at-least-3":      lambda a, b: a >= 3,
    "at-most-2":       lambda a, b: a <= 2,
    "between-3-and-6": lambda a, b: (a >= 3) & (a <= 6),
    "even":            lambda a, b: (a % 2) == 0,
    "most":            lambda a, b: a > b,
    "at-least-half":   lambda a, b: 2 * a >= _n(a, b),
    "third":           lambda a, b: 3 * a >= _n(a, b),
    "two-thirds":      lambda a, b: 3 * a >= 2 * _n(a, b),
    # non-convex, boundaries near the edges: fewer than 10% or more than 90%
    "edge":            lambda a, b: (10 * a < _n(a, b)) | (10 * a > 9 * _n(a, b)),
    # convex, boundaries near the centre: between 40% and 60% inclusive
    "center":          lambda a, b: (5 * a >= 2 * _n(a, b)) & (5 * a <= 3 * _n(a, b)),
}

# Asymptotic proportion profiles (boundary points in (0,1)); used by the boundary law.
BOUNDARIES = {
    "most": [0.5], "at-least-half": [0.5], "third": [1/3], "two-thirds": [2/3],
    "edge": [0.1, 0.9], "center": [0.4, 0.6],
    "some": [], "all": [], "no": [], "not-all": [], "at-least-3": [], "at-most-2": [],
    "between-3-and-6": [],
}

def truth(name, a, b):
    return np.asarray(Q[name](np.asarray(a), np.asarray(b)), dtype=bool)
