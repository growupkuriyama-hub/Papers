"""Unary signatures vs string typing: example showing the sort-0 condition of
canonical substitutability is an extra requirement.

States {0,1}, leaf value 0. Letters: x,u -> identity, y -> swap, v -> const 0.
L = {xu, xv, yu} read as chains ending at the leaf.
(1) typed (sort-1 type = induced map) substitutability of nonempty string factors: holds.
(2) sort-0 condition (suffixes p[a] with equal state sharing a prefix): fails.
"""
maps = {'x': (0, 1), 'u': (0, 1), 'y': (1, 0), 'v': (0, 0)}
def typ(w):
    m = (0, 1)
    for ch in reversed(w):          # word read root-to-leaf: leftmost applied last
        m = tuple(maps[ch][m[i]] for i in range(2))
    return m
L = {'xu', 'xv', 'yu'}
def facs(L):
    D = {}
    for w in L:
        for i in range(len(w)):
            for j in range(i + 1, len(w) + 1):
                D.setdefault(w[i:j], set()).add((w[:i], w[j:]))
    return D
F = facs(L)
ok1 = all(F[p] == F[q] for p in F for q in F
          if typ(p) == typ(q) and F[p] & F[q])
def suff(L):
    D = {}
    for w in L:
        for i in range(len(w)):
            D.setdefault(w[i:], set()).add(w[:i])
    return D
Sf = suff(L)
state = lambda w: typ(w)[0]
bad = [(p, q) for p in Sf for q in Sf if p < q and state(p) == state(q) and Sf[p] & Sf[q] and Sf[p] != Sf[q]]
print('string typed substitutable:', ok1)
print('sort-0 violations:', bad)
