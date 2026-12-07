"""Finite regressions for native projection and separate-anchor AND."""
import argparse
import itertools as it
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from transport import check,expand,ops_for,try_code

def perfect(f,i,x):
    t=(x,)
    for _ in range(i):
        t=(f,t,t)
    return t

def projection():
    def p(i,x): return perfect(2,i,x)
    code=(((2,0,p(0,0)),(2,0,p(2,0))),
          ((2,0,p(4,0)),(2,0,p(6,0))),((2,1,p(8,1)),))
    assert try_code(2,ops_for(2,[],[0,0,1,1],[0,1]),code,p(10,0),0,1,2) is None
    print('Projection: levels 1 and 2 pass, both languages and sorts.',flush=True)

def and_separate(n):
    def p(i,x): return perfect(3,i,x)
    tags=[p(0,0),p(2,0),p(8,0),p(4,1),p(6,1)]
    ops=ops_for(2,[],[0,0,0,1],[1,0,1])
    def words(i):
        if not i:
            return [(0,)]
        prev=words(i-1)
        return ([(1,)+x+y+(2,) for x in prev for y in prev]
                + [(3,)+x+(4,) for x in prev])
    ts=[]
    for w in words(n):
        dirs=((0,) if i==2 else (1,) if i==4 else (0,1) for i in w)
        for ds in it.product(*dirs):
            ts.append(expand((2,),tuple((3,d,tags[i]) for i,d in zip(w,ds))))
    for filt in (False,True):
        fail=check(2,ops,ts,lambda v:not filt or v==0)
        assert fail is None,(n,filt,fail)
    print(f'AND with separate anchor: level {n}, {len(ts)} trees; both languages and sorts pass.',flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--and-n',type=int,default=1)
    args=a.parse_args()
    projection()
    and_separate(args.and_n)
