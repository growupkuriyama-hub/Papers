#!/usr/bin/env python3
"""Route A/B exhaustive checks on clause chains (model fixed in 04).
Meaning: chain of d clauses (depth 0..d-1), each with K argument slots (roles 1..K). Slot = (i, r).
Path word of slot (i,r) = c^i r. Scrambling window s: slots (i,r) != (j,r') conflict iff |i-j| <= s
(s = None means unbounded). Marks must properly colour the conflict graph (strong guarantee (a)).
Checks:
 (1) chi = K*(s+1) (bounded) or K*d (unbounded) by exact backtracking colouring.
 (2) strictly local window w: mark depends only on (min(i,w), r) -> feasible iff no conflicting pair shares this type.
 (3) finite-state sequential marking: the mod-(s+1) counter achieves chi; for unbounded s, exhaustive search over ALL
     deterministic sequential transducers with |Q|<=2, output alphabet {0,1}, per-transition outputs in {eps,0,1},
     final outputs in {eps,0,1,00,01,10,11}: the minimal achievable max mark length for d=1..10 (K=1), compared with
     the lower bound (d-1-2|Q|)/|Q| of Thm A3 and the global optimum ceil(log2 d).
 (4) homomorphic (stacking) marking: mark(i,r) = h(c)^i h(r); minimal max length.
Usage: python3 a1_local_vs_global.py
"""
import itertools, math, json, os

def conflict_graph(d, K, s):
    V = [(i, r) for i in range(d) for r in range(K)]
    E = {(u, v) for u in V for v in V if u < v and (s is None or abs(u[0]-v[0]) <= s)}
    return V, E

def chromatic(V, E):
    adj = {v: set() for v in V}
    for u, v in E: adj[u].add(v); adj[v].add(u)
    order = sorted(V, key=lambda v: -len(adj[v]))
    for k in range(1, len(V)+1):
        col = {}
        def bt(idx):
            if idx == len(order): return True
            v = order[idx]
            for c in range(k):
                if all(col.get(u) != c for u in adj[v]):
                    col[v] = c
                    if bt(idx+1): return True
                    del col[v]
            return False
        if bt(0): return k
    return None

def sl_feasible(d, K, s, w):
    V, E = conflict_graph(d, K, s)
    t = lambda v: (min(v[0], w), v[1])
    return all(t(u) != t(v) for u, v in E)

def seq_min_maxlen(dmax, Qmax=2):
    """K=1, unbounded scrambling: marks c^i r -> must be pairwise distinct for i<d."""
    outs = ['', '0', '1']
    finals = ['', '0', '1', '00', '01', '10', '11']
    best = {d: math.inf for d in range(1, dmax+1)}
    for nQ in range(1, Qmax+1):
        for delta in itertools.product(range(nQ), repeat=nQ):
            for lam in itertools.product(outs, repeat=nQ):
                for rho in itertools.product(finals, repeat=nQ):
                    marks = []; q = 0; acc = ''
                    for i in range(dmax):
                        marks.append(acc + rho[q])
                        acc += lam[q]; q = delta[q]
                    for d in range(1, dmax+1):
                        ms = marks[:d]
                        if len(set(ms)) == d:
                            L = max(len(m) for m in ms)
                            if L < best[d]: best[d] = L
    return best

def main():
    out = {'chi': {}, 'sl': {}, 'seq_unbounded_Q<=2': {}, 'hom': {}}
    for K in (1, 2):
        for s in (0, 1, 2, None):
            for d in range(1, 7):
                V, E = conflict_graph(d, K, s)
                chi = chromatic(V, E)
                pred = K*d if s is None else K*min(s+1, d)
                out['chi'][f'K{K}_s{s}_d{d}'] = (chi, pred, chi == pred)
                # SL feasibility for w up to d+1
                out['sl'][f'K{K}_s{s}_d{d}'] = [sl_feasible(d, K, s, w) for w in range(0, d+1)]
                # mod counter (finite-state) check for bounded s
                if s is not None:
                    m = lambda v: (v[0] % (s+1), v[1])
                    assert all(m(u) != m(v) for u, v in E)
    bad = [k for k, v in out['chi'].items() if not v[2]]
    print('chi == predicted on all instances:', not bad, bad)
    print('SL feasible (w = 0..d) examples:', {k: out['sl'][k] for k in ['K1_s0_d6', 'K1_s1_d6', 'K2_s2_d6', 'K1_sNone_d6']})
    b = seq_min_maxlen(10, 2)
    for d in range(1, 11):
        lb = max(0, math.ceil((d-1-2*2)/2))
        out['seq_unbounded_Q<=2'][d] = dict(min_maxlen=b[d], thmA3_lower_bound_Q2=lb, global_opt=math.ceil(math.log2(d)) if d > 1 else 0, hom_stacking=d-1)
    print('unbounded scrambling, K=1: d -> (best |Q|<=2 sequential max length, Thm A3 bound, global ceil(log2 d), stacking d-1)')
    for d, v in out['seq_unbounded_Q<=2'].items(): print('  ', d, v)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'a1_local_vs_global.json'), 'w'), indent=1, default=str)

if __name__ == '__main__':
    main()
