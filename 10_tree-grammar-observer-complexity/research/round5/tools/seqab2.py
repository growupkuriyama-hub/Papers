"""Fast test of the ordered term condition for a given linear polynomial with all classes = B
(or given classes), via kernels: TC(X,Y,E) holds iff for every e the partition of the Y-tuples
induced by y -> pi(a,y,e) is the same for all a."""
import itertools
def make_eval(f, n, k):
    return lambda p: f[sum(v * n ** (k - 1 - i) for i, v in enumerate(p))]
def tc(f, n, k, X, Y, E, dom):
    ev = make_eval(f, n, k)
    for e in itertools.product(*[dom[i] for i in E]):
        ref = None
        for a in itertools.product(*[dom[i] for i in X]):
            lab = {}; part = []
            for y in itertools.product(*[dom[i] for i in Y]):
                p = [0] * k
                for i, v in zip(X, a): p[i] = v
                for i, v in zip(Y, y): p[i] = v
                for i, v in zip(E, e): p[i] = v
                val = ev(p)
                part.append(lab.setdefault(val, len(lab)))
            part = tuple(part)
            if ref is None: ref = part
            elif part != ref: return False
    return True
def seq_order(f, n, k, dom=None):
    if dom is None: dom = [range(n)] * k
    for order in itertools.permutations(range(k)):
        ok = True
        for a in range(1, k):
            for b in range(a + 2, k + 1):        # |Y| >= 2; |Y| = 1 is trivial for injective translations
                if not tc(f, n, k, order[:a], order[a:b], order[b:], dom): ok = False; break
            if not ok: break
        if ok: return order
    return None
