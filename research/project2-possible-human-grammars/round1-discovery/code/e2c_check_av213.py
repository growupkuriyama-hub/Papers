#!/usr/bin/env python3
"""E2c: verify U_n({>,<,<B,>Bx}) == Av_n(213) and U_n({>,<,>B,<Bx}) == Av_n(312) for n<=NMAX (default 8)."""
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from e2_ccg_fibres import gen
def av213(p):
    n=len(p)
    for i in range(n):
        for j in range(i+1,n):
            if p[j] < p[i]:
                if any(p[k] > p[i] for k in range(j+1,n)): return False
    return True
def av312(p): return av213(tuple(reversed(p)))
NMAX = int(sys.argv[1]) if len(sys.argv)>1 else 8
for n in range(1, NMAX+1):
    for R, test, name in [({'>','<','<B','>Bx'}, av213, 'Av(213)'), ({'>','<','>B','<Bx'}, av312, 'Av(312)')]:
        U=set()
        for d in itertools.product('/\\', repeat=n-1): U |= gen(d, R, n)
        A={p for p in itertools.permutations(range(1,n+1)) if test(p)}
        print(n, name, len(U), len(A), U==A)
