"""Shared helpers for the hierarchical-observation experiments.
Dyck conventions: opening brackets are '(' '[' (and 'a' for D_1),
closing ')' ']' (and 'b' for D_1)."""
from functools import lru_cache

# ---------- bicyclic monoid: element (i, j) = b^i a^j (debt i, rise j) ----------
def bic_mul(x, y):
    i, j = x; k, l = y
    return (i + max(0, k - j), l + max(0, j - k))

def bic_of(w, call="a", ret="b"):
    """Height observer: call letters push, return letters pop, others ignored.
    call/ret may be strings of several letters."""
    e = (0, 0)
    for ch in w:
        if ch in call: e = bic_mul(e, (0, 1))
        elif ch in ret: e = bic_mul(e, (1, 0))
    return e

# ---------- typed Dyck reduction (polycyclic with zero) ----------
PAIR = {")": "(", "]": "[", "b": "a"}
OPEN = set(PAIR.values())

def dyck_reduce(w):
    """Return (alpha, beta): unmatched closings, unmatched openings; or None (zero)."""
    alpha, stack = [], []
    for ch in w:
        if ch in OPEN:
            stack.append(ch)
        elif ch in PAIR:
            if stack:
                if stack[-1] != PAIR[ch]:
                    return None
                stack.pop()
            else:
                alpha.append(ch)
        else:
            raise ValueError(ch)
    return ("".join(alpha), "".join(stack))

def in_dyck(w):
    r = dyck_reduce(w)
    return r == ("", "")

# ---------- if-then language  S -> a S c S | p ----------
def in_ifthen(w):
    @lru_cache(maxsize=None)
    def S(i):
        res = set()
        if i < len(w) and w[i] == "p":
            res.add(i + 1)
        if i < len(w) and w[i] == "a":
            for j in S(i + 1):
                if j < len(w) and w[j] == "c":
                    res |= S(j + 1)
        return frozenset(res)
    return len(w) in S(0)
