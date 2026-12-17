"""Sequential abelianness of 1_B tested on linear polynomials of arity <= 3 (one binary operation,
all constants).  F[V] = set of maps B^V -> B given by linear terms with variable set exactly V."""
import itertools
def translations(t, n):
    gens = [tuple(t[c][x] for x in range(n)) for c in range(n)] + [tuple(t[x][c] for x in range(n)) for c in range(n)]
    T = {tuple(range(n))}; fr = list(T)
    while fr:
        nf = []
        for u in fr:
            for g in gens:
                w = tuple(g[u[x]] for x in range(n))
                if w not in T: T.add(w); nf.append(w)
        fr = nf
    return T
def linear_polys(t, n, k, cap=400000):
    """dict: frozenset(V) -> set of functions, a function on V (sorted) is a tuple indexed by
    itertools.product(range(n), repeat=len(V))."""
    T = translations(t, n)
    F = {}
    for v in range(k): F[frozenset([v])] = set(T)
    for size in range(2, k + 1):
        for V in itertools.combinations(range(k), size):
            V = frozenset(V); Vs = sorted(V); pts = list(itertools.product(range(n), repeat=size))
            base = set()
            for r in range(1, size):
                for V1 in itertools.combinations(Vs, r):
                    V1 = frozenset(V1); V2 = V - V1
                    s1, s2 = sorted(V1), sorted(V2)
                    i1 = [Vs.index(v) for v in s1]; i2 = [Vs.index(v) for v in s2]
                    idx1 = {p: j for j, p in enumerate(itertools.product(range(n), repeat=len(s1)))}
                    idx2 = {p: j for j, p in enumerate(itertools.product(range(n), repeat=len(s2)))}
                    for f1 in F[V1]:
                        for f2 in F[V2]:
                            base.add(tuple(t[f1[idx1[tuple(p[i] for i in i1)]]][f2[idx2[tuple(p[i] for i in i2)]]] for p in pts))
                    if len(base) > cap: return None
            S = set(); fr = list(base); S |= base
            while fr:
                nf = []
                for f in fr:
                    for u in T:
                        w = tuple(u[x] for x in f)
                        if w not in S: S.add(w); nf.append(w)
                if len(S) > cap: return None
                fr = nf
            F[V] = S
    return F
def seq_ok(f, n, k):
    """Is there an order of the k variables such that the ordered term condition holds (classes = B)?"""
    pts = {p: j for j, p in enumerate(itertools.product(range(n), repeat=k))}
    val = lambda p: f[pts[p]]
    for order in itertools.permutations(range(k)):
        ok = True
        for a in range(1, k):
            for b in range(a + 1, k + 1):
                X, Y, E = order[:a], order[a:b], order[b:]
                for e in itertools.product(range(n), repeat=len(E)):
                    for c in itertools.product(range(n), repeat=len(Y)):
                        for d in itertools.product(range(n), repeat=len(Y)):
                            if c == d: continue
                            eqs = []
                            for xa in itertools.product(range(n), repeat=len(X)):
                                def P(xv, yv):
                                    p = [0] * k
                                    for i, v in zip(X, xv): p[i] = v
                                    for i, v in zip(Y, yv): p[i] = v
                                    for i, v in zip(E, e): p[i] = v
                                    return val(tuple(p))
                                eqs.append(P(xa, c) == P(xa, d))
                            if any(eqs) and not all(eqs): ok = False; break
                        if not ok: break
                    if not ok: break
                if not ok: break
            if not ok: break
        if ok: return order
    return None
