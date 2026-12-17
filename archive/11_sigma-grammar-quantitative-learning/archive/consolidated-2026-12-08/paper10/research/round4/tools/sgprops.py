"""Semigroup-theoretic predicates for finite semigroups given by tables."""
import itertools
def min_ideal(t, n):
    K = set(range(n))
    for a in range(n):
        I = {a} | {t[x][a] for x in range(n)} | {t[a][y] for y in range(n)} | {t[t[x][a]][y] for x in range(n) for y in range(n)}
        K &= I
    return K
def idempotents(t, n, X=None):
    return {e for e in (range(n) if X is None else X) if t[e][e] == e}
def products_len(t, n, m):
    P = set(range(n))
    for _ in range(m - 1): P = {t[x][y] for x in P for y in range(n)}
    return P
def rect_group_nil_ext(t, n):
    K = min_ideal(t, n)
    E = idempotents(t, n, K)
    band = all(t[e][f] in E for e in E for f in E)
    nil = products_len(t, n, n + 1) <= K
    return band and nil

def idempotents_in_min_ideal(t, n):
    K = min_ideal(t, n)
    return idempotents(t, n) <= K
def local_group(t, n):
    """eSe is a group for every idempotent e (a monoid with identity e in which every element is invertible)."""
    for e in idempotents(t, n):
        M = {t[t[e][s]][e] for s in range(n)}
        if any(not any(t[x][y] == e for y in M) for x in M): return False
    return True
