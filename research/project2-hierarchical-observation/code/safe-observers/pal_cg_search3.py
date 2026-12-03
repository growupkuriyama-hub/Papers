"""EXPERIMENT ONLY. Cg(ab, aabb) on Pal, words up to length 13, contexts <= 5."""
import itertools, sys
sys.path.insert(0, ".")
import importlib
src = open("pal_cg_search.py").read().split("C = 4")[0]
exec(src)
ispal = lambda w: w == w[::-1]
x, y, N, C = "ab", "aabb", 13, 5
cls = classes(x, y, N)
cid = {w: k for k, c in enumerate(cls) for w in c}
seen = {}; hit = None; ctx = words(C)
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
