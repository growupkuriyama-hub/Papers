"""Decidable sufficient condition for Corollary 3.18: a chain of congruences whose factors are
abelian (full term condition, solvable.abelian_M) or cancellative (every basic translation
injective on every class)."""
from functools import lru_cache
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'round2', 'tools'))
from solvable import congruences, abelian_M
def cancellative(tab, n, cls):
    classes = {}
    for x in range(n): classes.setdefault(cls[x], []).append(x)
    for K in classes.values():
        for c in range(n):
            if len({tab[c][x] for x in K}) < len(K) or len({tab[x][c] for x in K}) < len(K): return False
    return True
@lru_cache(maxsize=None)
def mixed_chain(tabt, n):
    """Returns a list of layer kinds from the bottom, or None."""
    tab = [list(r) for r in tabt]
    if n == 1: return []
    for P, cls in congruences(tab, n):
        kind = 'canc' if cancellative(tab, n, cls) else ('ab' if abelian_M(tab, n, cls) else None)
        if kind is None: continue
        m = len(P)
        qt = [[None] * m for _ in range(m)]
        for x in range(n):
            for y in range(n): qt[cls[x]][cls[y]] = cls[tab[x][y]]
        rest = mixed_chain(tuple(tuple(r) for r in qt), m)
        if rest is not None: return [kind] + rest
    return None
