"""Independent multigraph test for branching at a mergeable pair."""
import csv
import gzip
import itertools as it
import json
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from census import grammar,ground

def classify(k, us, f, cs):
    fibre=ground(k,grammar(k,us,f,cs))
    frames=list(us)
    if f:
        for side,v in it.product((0,1),range(k)):
            m=tuple(f[x*k+v] if side==0 else f[v*k+x] for x in range(k))
            # There is one edge per *syntactically distinct* frame.
            frames.extend([m]*len(fibre[v]))
    pairs=list(it.combinations(range(k),2))
    edges={p:[tuple(sorted((g[p[0]],g[p[1]]))) for g in frames] for p in pairs}
    def reach(p):
        todo=[p]
        seen={p}
        while todo:
            for q in edges.get(todo.pop(),()):
                if q not in seen:
                    seen.add(q); todo.append(q)
        return seen
    R={p:reach(p) for p in pairs}
    merge={p for p in pairs if any(a==b for a,b in R[p])}
    have_cycle=False
    for p in merge:
        internal=sum(q in merge and p in R[q] for q in edges[p])
        have_cycle |= bool(internal)
        if internal>=2:
            return 'neutral-code'
    return 'cyclic' if have_cycle else 'LG'

tested=0
for path in sorted(here.glob('[23]-*.csv.gz')):
    with gzip.open(path,'rt',encoding='utf-8') as r:
        for row in csv.DictReader(r):
            us,f,cs,_,_,want,_=map(json.loads,row.values())
            got=classify(int(path.name[0]),us,f,cs)
            if got!=want:
                raise AssertionError((path.name,us,f,cs,want,got))
            tested+=1
print('Exact optimum-word test agrees with unordered pair-graph test on',tested,'orbits.')
