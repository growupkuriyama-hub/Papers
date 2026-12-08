"""Exact finite tests of fresh and shared-syntax padding."""
import sys
from pathlib import Path
from itertools import combinations,product
from functools import lru_cache
p=Path(__file__).resolve()
sys.path.insert(0,str(p.parents[3]/'native-coding-reproduction'))
from tree_subst import Checker

def chk(L,ops):
    return tuple(k[2] for k in Checker(ops,(0,1)).run(L)[:2])

def pad(t,leaf):
    return t if len(t)==1 else ('F',pad(t[1],leaf),pad(t[2],leaf),leaf)

@lru_cache(None)
def trees(depth):
    a=[('a',),('b',)]
    if depth:
        a += [('f',l,r) for l,r in product(trees(depth-1),repeat=2)]
    return sorted(set(a))

def main():
    ts=trees(2)
    counter=None
    checks=0
    for tab in product(range(2),repeat=4):
        b=lambda x,y:tab[2*x+y]
        old={'a':lambda:0,'b':lambda:1,'f':b}
        new={'a':lambda:0,'b':lambda:1,'p':lambda:0,'F':lambda x,y,z:b(x,y)}
        for L in combinations(ts,2):
            if any(chk(L,old)):
                continue
            assert not any(chk([pad(t,('p',)) for t in L],new)),(tab,L)
            checks+=1
            if counter is None and tab==(0,1,1,0):
                for leaf in (('a',),('b',)):
                    E=[pad(t,leaf) for t in L]
                    v=chk(E,new)
                    if any(v):
                        counter=tab,L,leaf,E,v
                        print('Shared-padding witness:',counter,flush=True)
    print('Fresh padding: successful exhaustive two-tree comparisons:',checks)
    assert counter is not None

if __name__=='__main__':
    main()
