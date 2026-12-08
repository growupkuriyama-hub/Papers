"""Hierarchical criterion (layered cancellation) for Sigma_3 = {c0,c1,c2,f}.
Ranking rho with (H): for every (q1,q2), p=f(q1,q2), there is a jointly free set J with
rho(q_j) <= rho(p) for j not in J.  Level-k cancellation number kappa_k: fully sensitive switch
configurations whose hole-containing nodes all have base values of rank k (holes: base in D of rank
k, alternative in D), and where at every node the hole-containing positions avoid some valid J."""
import itertools, json, os, sys, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
B = (0, 1, 2)
def free_sets(tab, q):
    p = tab[q]; out = []
    for J in [(), (0,), (1,), (0, 1)]:
        if all(tab[tuple(z[J.index(i)] if i in J else q[i] for i in (0, 1))] == p
               for z in itertools.product(B, repeat=len(J))):
            out.append(set(J))
    return out
def valid_Js(tab, q, rho):
    p = tab[q]
    return [J for J in free_sets(tab, q) if all(rho[q[i]] <= rho[p] for i in (0, 1) if i not in J)]
def condH(tab, rho):
    return all(valid_Js(tab, q, rho) for q in itertools.product(B, repeat=2))
def kappa_level(tab, rho, k, cap=100):
    D = {tab[q] for q in itertools.product(B, repeat=2)}
    f = lambda x, y: tab[(x, y)]
    def allowed(q, holes):            # some valid J avoids the hole positions
        return any(not (J & holes) for J in valid_Js(tab, q, rho))
    best = {}
    for p in D:
        if rho[p] != k: continue
        for q in D:
            if q != p: best[(p, frozenset([q]))] = 1
    if not best: return 1
    for rounds in range(80):
        new = {}
        def offer(st, n):
            b, S = st
            if b in S or rho[b] != k: return
            if new.get(st, 0) < n: new[st] = min(n, cap)
        items = list(best.items())
        for (b1, S1), n1 in items:
            for c in B:
                if allowed((b1, c), {0}): offer((f(b1, c), frozenset(f(x, c) for x in S1)), n1)
                if allowed((c, b1), {1}): offer((f(c, b1), frozenset(f(c, x) for x in S1)), n1)
            for (b2, S2), n2 in items:
                if allowed((b1, b2), {0, 1}):
                    S = frozenset([f(x, y) for x in S1 for y in S2 | {b2}] + [f(x, y) for x in S1 | {b1} for y in S2])
                    offer((f(b1, b2), S), n1 + n2)
        changed = False
        for st, n in new.items():
            if best.get(st, 0) < n: best[st] = n; changed = True
        if max(best.values()) >= cap: return float('inf')
        if not changed: return 1 + max(best.values())
    return float('inf')
def hier_certificate(tab):
    for rho in itertools.product(B, repeat=3):
        if not condH(tab, rho): continue
        ks = [kappa_level(tab, rho, k) for k in sorted(set(rho))]
        if all(x != float('inf') for x in ks):
            return rho, ks
    return None
if __name__ == '__main__':
    res = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_three_element_rel.json')))
    resid = res['residual_orbits']
    out = []
    for v in resid:
        tab = {(x, y): v[3 * x + y] for x in B for y in B}
        c = hier_certificate(tab)
        out.append((v, c))
        print([v[0:3], v[3:6], v[6:9]], '->', c)
    print('residual classes certified P by the hierarchical criterion:', sum(1 for _, c in out if c), 'of', len(out))
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_hier.json'), 'w'), default=str)
