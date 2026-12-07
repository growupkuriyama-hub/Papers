"""Differential check against the baseline tuple checker; exact AND witness."""
import csv
import gzip
import json
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here),str(here.parent.parent/'native-coding-reproduction')]
from tree_subst import Checker
from transport import check, frames, lists, ops_for, tree

tested=0
with gzip.open(here/'2-0-1-1.csv.gz','rt',encoding='utf-8') as f:
    for row in csv.DictReader(f):
        us,b,cs,_,_,cat,rows=map(json.loads,row.values())
        if cat!='neutral-code':
            continue
        ops=ops_for(2,us,b,cs)
        d=rows[0]
        z=d['resets'][0]
        x,a=z['anchors'][0]
        code=tuple(map(frames,(d['p'],d['q'],z['code'])))
        for n in (1,2):
            W=lists(code,tree(a),n)
            for only_reset in (False,True):
                T=[t for w,t in W if not only_reset or 2 in w]
                independently=Checker(dict(enumerate(ops)),list(range(2))).run(T)
                assert (check(2,ops,T,lambda _:True) is None)==all(
                    result[2]==0 for result in independently[:2])
                tested+=1

# f=AND, a=0, b=1; x=b, p=f(hole,b), q=f(b,hole), r=f(hole,a)
a,b=(0,),(1,)
def f(l,r): return (2,l,r)
def p(t): return f(t,b)
def q(t): return f(b,t)
def r(t): return f(t,a)
T=q(p(p(q(b))))
U=r(p(r(b)))
assert T==q(p(p(p(b))))
v=p(p(b))
assert q(p(v))==T
assert q(q(v)) not in {T,U}
ops=ops_for(2,[],[0,0,0,1],[0,1])
assert check(2,ops,[T,U],lambda _:True)['sort']==1
print('Differential checks:',tested,'; explicit AND witness: PASS')
