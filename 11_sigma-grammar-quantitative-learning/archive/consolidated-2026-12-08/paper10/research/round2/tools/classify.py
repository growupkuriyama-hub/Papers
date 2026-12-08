"""General classifier for observers with ALL elements as constants and one binary symbol f on
B = {0..n-1}.  E-certificates: conjunctive context (absolute, or relative to a subset closed under
the context map; arbitrary outer translation u -- reducible to rooted, Thm 5.18).  P-certificates:
kappa_D (Thm 3.10), cost ranking (Prop 3.11), layered cancellation (Prop 3.12), congruence criterion
(Thm 3.13) with recursively certified quotient.  All exact (finite monoids / finite abstractions)."""
import itertools
from functools import lru_cache

def translations(tab, n):
    B = range(n)
    gens = {tuple(tab[c][p] for p in B) for c in B} | {tuple(tab[p][c] for p in B) for c in B}
    P = {tuple(B)}; fr = [tuple(B)]
    while fr:
        u = fr.pop()
        for g in gens:
            w = tuple(g[u[p]] for p in B)
            if w not in P: P.add(w); fr.append(w)
    return P

def binary_maps(tab, n):
    """distinct maps of rooted 2-contexts f(v1 x, v2 y) / f(v2 y, v1 x)"""
    P = translations(tab, n); B = range(n)
    maps = set()
    for v1 in P:
        for v2 in P:
            maps.add(tuple(tab[v1[x]][v2[y]] for x in B for y in B))
            maps.add(tuple(tab[v2[y]][v1[x]] for x in B for y in B))
    return P, maps

def conj_certificate(tab, n):
    B = range(n); P, maps = binary_maps(tab, n)
    subsets = [frozenset(s) for k in range(2, n + 1) for s in itertools.combinations(B, k)]
    for m in maps:
        for u in P:                                   # outer translation
            mu = tuple(u[v] for v in m)
            for S in subsets:
                if any(mu[x * n + y] not in S for x in S for y in S): continue
                for k in range(1, len(S)):
                    for R in itertools.combinations(sorted(S), k):
                        Rs = set(R)
                        if all((mu[x * n + y] in Rs) == (x in Rs and y in Rs) for x in S for y in S):
                            return ('abs' if len(S) == n else 'rel', sorted(S), sorted(R))
    return None

def deep(tab, n):
    return {tab[x][y] for x in range(n) for y in range(n)}

def kappa_generic(tab, n, leaf_ok, node_ok=lambda b: True, pos_ok=None, cap=60, rounds=60):
    """1 + sup #holes of fully sensitive configurations. leaf_ok(p,q): allowed hole (base p, alt q).
    node_ok(b): allowed base value of hole-containing nodes. pos_ok(q1,q2,holes): allowed node."""
    f = tab; B = range(n)
    best = {}
    for p in B:
        for q in B:
            if p != q and leaf_ok(p, q) and node_ok(p): best[(p, frozenset([q]))] = 1
    if not best: return 1
    for _ in range(rounds):
        items = list(best.items()); new = {}
        def offer(st, k):
            b, S = st
            if b in S or not node_ok(b): return
            if new.get(st, 0) < k: new[st] = min(k, cap)
        for (b1, S1), n1 in items:
            for c in B:
                if pos_ok is None or pos_ok((b1, c), {0}):
                    offer((f[b1][c], frozenset(f[x][c] for x in S1)), n1)
                if pos_ok is None or pos_ok((c, b1), {1}):
                    offer((f[c][b1], frozenset(f[c][x] for x in S1)), n1)
            for (b2, S2), n2 in items:
                if pos_ok is None or pos_ok((b1, b2), {0, 1}):
                    S = frozenset([f[x][y] for x in S1 for y in S2 | {b2}] + [f[x][y] for x in S1 | {b1} for y in S2])
                    offer((f[b1][b2], S), n1 + n2)
        ch = False
        for st, k in new.items():
            if best.get(st, 0) < k: best[st] = k; ch = True
        if max(best.values()) >= cap: return float('inf')
        if not ch: return 1 + max(best.values())
    return float('inf')

def kappa_D(tab, n):
    D = deep(tab, n)
    return kappa_generic(tab, n, lambda p, q: p in D and q in D)

def free_sets(tab, n, q):
    p = tab[q[0]][q[1]]; out = []
    for J in [(), (0,), (1,), (0, 1)]:
        ok = True
        for z in itertools.product(range(n), repeat=len(J)):
            qq = [q[0], q[1]]
            for idx, j in enumerate(J): qq[j] = z[idx]
            if tab[qq[0]][qq[1]] != p: ok = False; break
        if ok: out.append(set(J))
    return out

def _rank_ok(tab, n, FS, rho, strict):
    for q, Js in FS.items():
        p = tab[q[0]][q[1]]; okq = False
        for J in Js:
            rest = [i for i in (0, 1) if i not in J]
            if strict:
                hi = [i for i in rest if rho[q[i]] >= rho[p]]
                if len(hi) <= 1 and all(rho[q[i]] == rho[p] for i in hi): okq = True; break
            else:
                if all(rho[q[i]] <= rho[p] for i in rest): okq = True; break
        if not okq: return False
    return True

def ranking_certificate(tab, n):
    FS = {q: free_sets(tab, n, q) for q in itertools.product(range(n), repeat=2)}
    for rho in itertools.product(range(n), repeat=n):
        if _rank_ok(tab, n, FS, rho, True): return ('rank', rho)
    return None

def admissible_rankings(tab, n):
    FS = {q: free_sets(tab, n, q) for q in itertools.product(range(n), repeat=2)}
    for rho in itertools.product(range(n), repeat=n):
        if _rank_ok(tab, n, FS, rho, False): yield rho

def layered_certificate(tab, n):
    D = deep(tab, n)
    B = range(n)
    FS = {q: free_sets(tab, n, q) for q in itertools.product(B, repeat=2)}
    for rho in admissible_rankings(tab, n):
        def valid(q, holes):
            p = tab[q[0]][q[1]]
            return any(not (J & holes) and all(rho[q[i]] <= rho[p] for i in (0, 1) if i not in J) for J in FS[q])
        ok = True
        for k in sorted(set(rho)):
            kk = kappa_generic(tab, n, lambda p, q: p in D and q in D and rho[p] == k,
                               node_ok=lambda b: rho[b] == k, pos_ok=valid)
            if kk == float('inf'): ok = False; break
        if ok: return ('layered', rho)
    return None

def set_partitions(elems):
    elems = list(elems)
    if not elems: yield []; return
    first, rest = elems[0], elems[1:]
    for part in set_partitions(rest):
        for i in range(len(part)):
            yield part[:i] + [part[i] | {first}] + part[i + 1:]
        yield part + [{first}]

def congruence_certificate(tab, n, depth=0):
    B = range(n); D = deep(tab, n)
    for P in set_partitions(B):
        if len(P) == n: continue          # identity congruence
        cls = {x: i for i, b in enumerate(P) for x in b}
        if not all(cls[tab[x][y]] == cls[tab[x2][y2]] for x in B for x2 in B for y in B for y2 in B
                   if cls[x] == cls[x2] and cls[y] == cls[y2]):
            continue
        m = len(P)
        qt = [[None] * m for _ in range(m)]
        for x in B:
            for y in B: qt[cls[x]][cls[y]] = cls[tab[x][y]]
        qcert = classify(tuple(tuple(r) for r in qt), m, depth + 1) if m > 1 else ('P', 'trivial')
        if qcert[0] != 'P': continue
        k = kappa_generic(tab, n, lambda p, q: p in D and cls[q] == cls[p])
        if k != float('inf'): return ('congruence', [sorted(b) for b in P], k, qcert)
    return None

@lru_cache(maxsize=None)
def classify(tab, n, depth=0):
    tab = [list(r) for r in tab]
    c = conj_certificate(tab, n)
    if c: return ('E', c)
    if n == 1: return ('P', 'trivial')
    k = kappa_D(tab, n)
    if k != float('inf'): return ('P', ('kappaD', k))
    r = ranking_certificate(tab, n)
    if r: return ('P', r)
    g = congruence_certificate(tab, n, depth)
    if g: return ('P', g)
    l = layered_certificate(tab, n)
    if l: return ('P', l)
    return ('?', None)
