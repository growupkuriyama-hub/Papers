"""EXPERIMENT ONLY. Faster variant of pal_cg_search.py: for each context
(u,v) (|u|,|v| <= C) collect, per Cg-class, the distinct words w with uwv in
Pal; two distinct words in one class with a common context = conflict."""
import itertools, sys
from collections import defaultdict
sys.path.insert(0, ".")
from pal_cg_search import classes, words
ispal = lambda w: w == w[::-1]
for x, y, N, C in [("a", "babb", 11, 5), ("ab", "aabb", 11, 5)]:
    cls = classes(x, y, N)
    cid = {}
    for k, c in enumerate(cls):
        for w in c: cid[w] = k
    seen = {}; hit = None
    ctx = words(C)
    for w, k in cid.items():
        if not w: continue
        for u in ctx:
            for v in ctx:
                if ispal(u + w + v):
                    key = (u, v, k)
                    if key in seen and seen[key] != w: hit = (seen[key], w, u, v); break
                    seen.setdefault(key, w)
            if hit: break
        if hit: break
    print(f"Cg({x},{y}) up to length {N}, contexts <= {C}: classes {len(cls)}, conflict: {hit}")
    sys.stdout.flush()
