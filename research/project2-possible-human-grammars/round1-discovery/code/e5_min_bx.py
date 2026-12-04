#!/usr/bin/env python3
"""E5 (exploratory, added for 11): for each separable order pi, c(pi) = min number of <Bx nodes over all
CCG derivations of pi (slash vector is forced: d = IDes(pi) by Lemma A.1). Compare with simple statistics:
number of 213 occurrences, and k(pi) = number of nodes of the canonical separating tree ... (only tabulated)."""
import itertools, sys, os, json, collections
from functools import lru_cache
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from e2_ccg_fibres import rule_of, ides

def min_bx_all(n):
    res = {}
    for d in itertools.product('/\\', repeat=n-1):
        @lru_cache(None)
        def G(i, j):
            if i == j: return {(i,): 0}
            out = {}
            for k in range(i, j):
                r = rule_of(d[k-1], d[j-1] if j < n else None, j, n)
                c = 1 if r == '<Bx' else 0
                for L, cl in G(i, k).items():
                    for R, cr in G(k+1, j).items():
                        p = L+R if d[k-1] == '/' else R+L
                        v = cl+cr+c
                        if p not in out or v < out[p]: out[p] = v
            return out
        res.update(G(1, n))
    return res

def occ213(p):
    n=len(p); return sum(1 for a,b,c in itertools.combinations(range(n),3) if p[b]<p[a]<p[c])

out={}
for n in range(3, 8):
    m = min_bx_all(n)
    dist = collections.Counter(m.values())
    # is c(pi) a function of the 213-occurrence count? check monotone relation
    pairs = collections.defaultdict(set)
    for p,v in m.items(): pairs[v].add(occ213(p))
    print(n, 'dist of min #<Bx:', dict(sorted(dist.items())), ' 213-occurrence ranges per value:', {k:(min(s),max(s)) for k,s in sorted(pairs.items())})
    out[n] = {''.join(map(str,p)):v for p,v in m.items()} if n<=5 else dict(sorted(dist.items()))
print('n=4 non-core orders and their min #<Bx:', {k:v for k,v in out[4].items() if v>0})
os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)),'out'),exist_ok=True)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'out','e5_min_bx.json'),'w'), indent=1)
