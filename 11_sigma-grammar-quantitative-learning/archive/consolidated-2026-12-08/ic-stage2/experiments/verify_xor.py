"""Exhaustive stage-2 regression for the compact affine code.

Run with native-coding-reproduction/tree_subst.py on PYTHONPATH,
or let the tool locate it relative to the checked-in stage2 directory.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
for parent in HERE.parents:
    p = parent / "native-coding-reproduction"
    if (p / "tree_subst.py").is_file():
        sys.path.insert(0, str(p))
        break
from tree_subst import Checker

A = ("a",)
Q = [("R", A)]
for j in range(4):
    Q.append(("F", Q[-1], Q[-1]))
TAGS = {"u": Q[1], "b": Q[3], "m": Q[4]}

@lru_cache(None)
def words(n):
    if n == 0:
        return ("u",)
    child = words(n-1)
    return tuple("b"+l+r+"b" for l in child for r in child) + tuple("c"+l+"c" for l in child)

def encodings(w, anchor):
    w += "m"
    for dirs in product((0, 1), repeat=sum(g != "c" for g in w)):
        spine = anchor
        d = iter(dirs)
        for frame in reversed(w):
            if frame == "c":
                spine = ("R", spine)
            elif next(d) == 0:
                spine = ("F", spine, TAGS[frame])
            else:
                spine = ("F", TAGS[frame], spine)
        yield spine

def cases():
    for delta,y,a in product((0,1), repeat=3):
        if a != y or delta != y:
            yield delta,y,a

def rows(delta,y,a,n,mode):
    ops = {"F":lambda x,z:x^z^delta,"R":lambda _:y,"a":lambda:a}
    anchor = A if a != y else ("F",A,A)
    expect_anchor = a if a != y else delta
    W = tuple(w for w in words(n) if mode=="full" or "c" in w)
    L = set()
    parsed = set()
    for w in W:
        for t in encodings(w, anchor):
            assert t not in L
            L.add(t)
        parsed.add(w)
    assert len(parsed) == len(W)
    c = Checker(ops, (0,1))
    R = c.run(L)
    expected = {y,expect_anchor} if mode=="full" else {y}
    for w in W:
        sample = next(encodings(w,anchor))
        val = y if "c" in w else expect_anchor
        assert val in expected
        assert c.tval[c.load(sample)[-1][0]] == val
    # Individual orientations do not alter the evaluation: symmetric F.
    assert all(row[2] == 0 for row in R[:2]), R[:2]
    print(delta,y,a,n,mode,len(L),*(row[:3] for row in R[:2]),flush=True)

def positive_control():
    # f(a) and r(a) share the empty ground context with equal type;
    # outer f accepts the first (ff(a) in L) but not the second.
    ops = {"a":lambda:0,"f":lambda _:0,"r":lambda _:0}
    A = ("a",)
    lang = [A, ("f",A), ("r",A), ("f",("f",A))]
    res = Checker(ops,(0,1)).run(lang)
    assert res[0][2] > 0 and res[1][2] > 0, res
    print("positive control: violations detected in sorts 0 and 1",flush=True)

if __name__ == "__main__":
    arg=ArgumentParser()
    arg.add_argument("-n",type=int,choices=(1,2),required=True)
    arg.add_argument("--tuple",nargs=3,type=int)
    arg.add_argument("--mode",choices=("full","filter"))
    args=arg.parse_args()
    positive_control()
    print("delta y a n mode trees (sort0 objs incidences violations) (sort1 objs incidences violations)",flush=True)
    for delta,y,a in ([tuple(args.tuple)] if args.tuple else cases()):
        for mode in ([args.mode] if args.mode else ["full","filter"]):
            rows(delta,y,a,args.n,mode)
