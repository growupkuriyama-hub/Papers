"""Finite experiment for Plan A (price of observer uncertainty).

For a finite target L and a class C of languages, every set-driven operator
that has characteristic samples for all of C must put into the
characteristic sample of L every word w such that L minus {w} is in C
(tell-tale argument, see 06_PROOF_ATTEMPTS.md, Lemma A0).

We compare, for the doubling family L_n of TCS #1 / 02-v3 (three letters
a, b, c), the set of such "forced" words for
  - the trivial observer (Clark--Eyraud class),
  - the fixed typing s_{U,3} (a, b -> 1, c -> zeta),
  - the union over all monoid observers with image size <= m (m = 2, 3).
Finite languages are context-free, so membership in C_h^cf of a finite
language is just h-substitutability.

This is a finite experiment; it proves nothing beyond the listed cases.
"""
import itertools
import sys
from collections import defaultdict


def doubling(n):
    E = {"a"}
    for _ in range(n):
        E = {"b" + x + y + "b" for x in E for y in E} | {"c" + x + "c" for x in E}
    return E


def monoids(order):
    """All monoid tables on {0..order-1} with identity 0 (not up to iso)."""
    elems = range(order)
    others = list(range(1, order))
    pairs = [(x, y) for x in others for y in others]
    res = []
    for vals in itertools.product(elems, repeat=len(pairs)):
        t = {}
        for x in elems:
            t[(0, x)] = x
            t[(x, 0)] = x
        for (p, v) in zip(pairs, vals):
            t[p] = v
        ok = all(t[(t[(x, y)], z)] == t[(x, t[(y, z)])]
                 for x in elems for y in elems for z in elems)
        if ok:
            res.append(t)
    return res


def observers(max_order, alphabet):
    obs = []
    for k in range(1, max_order + 1):
        for t in monoids(k):
            for img in itertools.product(range(k), repeat=len(alphabet)):
                obs.append((k, t, dict(zip(alphabet, img))))
    return obs


def h_value(t, letter_map, w):
    v = 0
    for ch in w:
        v = t[(v, letter_map[ch])]
    return v


def substitutable(K, typ):
    """typ: function word -> hashable type. Checks typed substitutability of
    the finite language K for nonempty factors."""
    D = defaultdict(set)
    for w in K:
        n = len(w)
        for i in range(n):
            for j in range(i + 1, n + 1):
                D[w[i:j]].add((w[:i], w[j:]))
    by_type_ctx = defaultdict(dict)  # (type, ctx) -> frozenset D
    for x, ctxs in D.items():
        fx = frozenset(ctxs)
        tx = typ(x)
        for c in ctxs:
            key = (tx, c)
            prev = by_type_ctx.get(key)
            if prev is None:
                by_type_ctx[key] = fx
            elif prev != fx:
                return False
    return True


def forced(L, typings):
    """Words w with L - {w} substitutable for at least one typing."""
    out = []
    for w in sorted(L, key=lambda z: (len(z), z)):
        K = L - {w}
        if any(substitutable(K, f) for f in typings):
            out.append(w)
    return out


def main():
    alphabet = "abc"
    trivial = [lambda x: 0]
    sU3 = [lambda x: 1 if "c" not in x else 0]
    for n in (1, 2, 3):
        L = doubling(n)
        print(f"n={n}: |L|={len(L)}, total length={sum(len(w) + 1 for w in L)}")
        for name, typs in (("trivial", trivial), ("s_U3", sU3)):
            f = forced(L, typs)
            print(f"  {name:8s}: forced={len(f)} words, size={sum(len(w)+1 for w in f)}")
        for m in (2, 3):
            obs = observers(m, alphabet)
            typs = [(lambda t, lm: (lambda x: h_value(t, lm, x)))(t, lm) for (_, t, lm) in obs]
            f = forced(L, typs)
            print(f"  <= {m} ({len(obs)} observers): forced={len(f)} words, size={sum(len(w)+1 for w in f)}")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
