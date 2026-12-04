#!/usr/bin/env python3
"""E2b (added after E2; exploratory extension, recorded in 09):
For each rule set R, the union over all slash vectors d of G(d,R) is a set of orders U_n(R).
Compare U_n(R) with classical classes Av(213), Av(312), Av(213,312), Sep, Av(231), Av(132) for n<=8.
"""
import itertools, sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from e2_ccg_fibres import gen, RULES

def contains(pi, pat):
    k = len(pat)
    for idx in itertools.combinations(range(len(pi)), k):
        sub = [pi[i] for i in idx]; o = sorted(sub)
        if tuple(o.index(x)+1 for x in sub) == pat: return True
    return False

def av(n, pats):
    return {p for p in itertools.permutations(range(1, n+1)) if not any(contains(p, q) for q in pats)}

CLASSES = {
    'Av(213)': [(2,1,3)], 'Av(312)': [(3,1,2)], 'Av(231)': [(2,3,1)], 'Av(132)': [(1,3,2)],
    'Av(213,312)': [(2,1,3),(3,1,2)], 'Sep': [(2,4,1,3),(3,1,4,2)],
    'Av(213,2413? no)': [(2,1,3)],
}

def main(NMAX=7):
    out = {}
    ref = {name: {n: av(n, pats) for n in range(1, NMAX+1)} for name, pats in CLASSES.items() if '?' not in name}
    for m in range(64):
        R = {RULES[t] for t in range(6) if m >> t & 1}
        if not {'>', '<'} <= R: continue  # both applications always available (linguistically necessary)
        sizes = []; matches = []
        Us = {}
        for n in range(1, NMAX+1):
            U = set()
            for d in itertools.product('/\\', repeat=n-1):
                U |= gen(d, R, n)
            Us[n] = U; sizes.append(len(U))
        for name, byn in ref.items():
            if all(Us[n] == byn[n] for n in range(1, NMAX+1)): matches.append(name)
        key = ','.join(sorted(R))
        out[key] = dict(sizes=sizes, equals=matches)
        print(f"R={{{key}}}: |U_n| n=1..{NMAX} = {sizes}  equals: {matches}")
    os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out'), exist_ok=True)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'e2b_rule_classes.json'), 'w'), indent=1)

if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
