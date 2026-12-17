"""Finite controls for the exact-two-leaf AND anchor obstructions.

By default, import the stage-1 checker from the permanent research tree.
A standalone replay also accepts --census-dir with transport.py / census.py.
"""
import argparse
from itertools import product
from pathlib import Path
import sys

arg=argparse.ArgumentParser()
arg.add_argument('--census-dir',type=Path,help='use stage-1 checker for independent comparison')
arg.add_argument('--quick',action='store_true',help='skip the expensive full level-two diagnostics')
args=arg.parse_args()
sys.path.insert(0,str(Path(__file__).resolve().parent))
if args.census_dir:
    sys.path.insert(0,str(args.census_dir.resolve()))
    from transport import check, expand, ops_for
else:
    from packed_check import check, expand, ops_for

A,B,D,F=(0,),(1,),(2,),3
def f(x,y): return F,x,y
def p(n,leaf=A):
    for _ in range(n):
        leaf=f(leaf,leaf)
    return leaf
def words(n):
    if not n:
        return [(0,)]
    prev=words(n-1)
    return ([(1,)+x+y+(2,) for x in prev for y in prev]
            +[(3,)+x+(4,) for x in prev])

TAGS=(p(0),p(2),p(4),p(1,B),p(3,B),p(5))
BODIES=((0,1),(0,1),(0,),(0,1),(1,),(1,))
OPS=ops_for(2,[],[0,0,0,1],[1,0,1])
def targets(n,anchor,body=BODIES,marker=False,reset_only=False):
    result=set()
    for w in words(n):
        if reset_only and 3 not in w:
            continue
        if marker:
            w+=(5,)
        for ds in product(*(body[i] for i in w)):
            result.add(expand(anchor,tuple((F,d,TAGS[i]) for i,d in zip(w,ds))))
    return result

def run(name,ts):
    def vs(t):
        return OPS[t[0]](*(vs(c) for c in t[1:]))
    bad={t for t in ts if vs(t)==0}
    good=ts-bad
    def summary(ts):
        if not ts:
            return '-'
        r=check(2,OPS,ts,lambda _:True)
        return ('PASS' if r is None else ('FAIL sort '+str(r['sort'])))
    desc=tuple(summary(x) for x in (ts,bad,good))
    print(name,len(ts), 'full/reset/neutral:',*desc,flush=True)
    return desc

for n in (1,2):
    assert run(f'separate anchor n={n}',targets(n,D))==('PASS',)*3
    for h in ((0,2) if n==2 and args.quick else (0,2,4,5)):
        run(f'perfect anchor h={h} n={n}',targets(n,p(h)))
    if n==2 and args.quick:
        continue
    for marker_dirs in ((1,),(0,1)):
        run(f'private maximum marker dirs={marker_dirs} n={n}',targets(n,p(1),BODIES[:-1]+(marker_dirs,),True))
    run(f'irregular anchor n={n}', targets(n,f(p(4),A))|targets(n,f(A,p(4))))
    run(f'mixed anchor n={n}', targets(n,f(A,B))|targets(n,f(B,A)))
    s=run(f'mixed structural reset n={n}',targets(n,f(A,B),reset_only=True)|targets(n,f(B,A),reset_only=True))
    if n==2:
        assert s[0]=='FAIL sort 0'

bad_control=list(BODIES)
bad_control[2]=(0,1)
bad_control[4]=(0,1)
if not args.quick:
    assert run('deliberately unlocked closing orientations n=2',
               targets(2,D,tuple(bad_control)))[0] != 'PASS'
base=p(1)
broken={f(base,base),f(A,f(base,B))}
assert run('positive control: deliberately broken two-tree language',broken)[0]=='FAIL sort 1'

P1=p(1);P2=p(2)
C3={f(P1,A),f(A,P1)}
C4={f(A,t) for t in C3}|{f(t,A) for t in C3}
atoms={f(t,B) for t in C4}|{f(B,P2)}
assert run('atoms 4-leaf comb/perfect in separate modes',atoms)[0] != 'PASS'
C1=lambda t:f(P1,t)
C2=lambda t:f(A,f(A,t))
K1=lambda t:f(f(t,A),B)
K2=lambda t:f(B,t)
assert K1(C1(A)) in atoms and K1(C2(A)) in atoms
assert K2(C1(P1)) in atoms and K2(C2(P1)) not in atoms
