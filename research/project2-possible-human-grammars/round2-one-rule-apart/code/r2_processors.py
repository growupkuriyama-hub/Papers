#!/usr/bin/env python3
"""R2-B: stack processors, defined BEFORE comparing with c (definitions fixed in 05 §2).

Input: word order pi (labels 1..n, 1 = highest in the selection chain), read left to right once.
Output order fixed: n, n-1, ..., 1 (interpret the most embedded element first; a head is output only
after everything it selects). Command labels of the input are assumed known to the processor.
State: (i = #words read, stack tuple bottom->top, e = next label to output).
Operations (cost in brackets):
  shift [0]           push pi[i]
  pop [0]             top == e  -> output e
  M1  extract1 [1]    a non-top stack cell equal to e is removed and output
  M2a blockTD [1]     a contiguous segment of the stack NOT containing the top, read top-down,
                      equals e, e-1, ..., e-l+1  -> output all  (l >= 1)
  M2b blockBU [1]     a contiguous segment (top allowed), read bottom-up, equals e, e-1, ..., e-l+1 (l >= 2
                      if the segment contains the top; l >= 1 otherwise)
  M2c = M2a + M2b
  M2a_len             as M2a but cost l
Machines: M0={shift,pop}; M1=M0+extract1; M2a, M2b, M2c, M2a_len.
p_M(pi) = offline minimum total cost to output everything (inf if impossible), by 0-1 BFS.
Online variant (greedy, no lookahead): pop/extract as soon as possible, else shift; reported for M0/M2a.
Usage: python3 r2_processors.py NMAX
"""
import itertools, sys, os, json, collections
from collections import deque
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r2_a1_cost import formula_cost
INF = float('inf')

def moves(state, pi, machine):
    i, st, e = state
    n = len(pi)
    out = []
    if i < n: out.append(((i+1, st + (pi[i],), e), 0))
    if st and st[-1] == e: out.append(((i, st[:-1], e-1), 0))
    L = len(st)
    if machine in ('M1',):
        for a in range(L-1):
            if st[a] == e: out.append(((i, st[:a] + st[a+1:], e-1), 1))
    if machine in ('M2a', 'M2c', 'M2a_len'):
        for a in range(L-1):
            for b in range(a+1, L):          # segment st[a:b], b <= L-1 so top excluded
                seg = st[a:b]
                td = tuple(reversed(seg))
                if td == tuple(range(e, e-len(seg), -1)):
                    out.append(((i, st[:a] + st[b:], e-len(seg)), len(seg) if machine == 'M2a_len' else 1))
    if machine in ('M2b', 'M2c'):
        for a in range(L):
            for b in range(a+1, L+1):
                seg = st[a:b]
                if b == L and len(seg) < 2: continue
                if seg == tuple(range(e, e-len(seg), -1)):
                    out.append(((i, st[:a] + st[b:], e-len(seg)), 1))
    return out

def pcost(pi, machine):
    n = len(pi)
    start = (0, (), n)
    dist = {start: 0}
    dq = deque([start])
    while dq:
        s = dq.popleft()
        ds = dist[s]
        if s[2] == 0: return ds
        for t, c in moves(s, pi, machine):
            nd = ds + c
            if nd < dist.get(t, INF):
                dist[t] = nd
                (dq.appendleft if c == 0 else dq.append)(t)
    return INF

def av213(p):
    n = len(p)
    return not any(p[j] < p[i] and any(p[k] > p[i] for k in range(j+1, n)) for i in range(n) for j in range(i+1, n))

def main(NMAX):
    machines = ['M0', 'M1', 'M2a', 'M2b', 'M2c', 'M2a_len']
    out = {}
    examples = {}
    for n in range(1, NMAX+1):
        res = {}
        for M in machines:
            acc = 0; acc_nonsep = 0; zero_eq_av213 = True; eq_c = 0; le_c = 0; ge_c = 0; sep_total = 0
            first_mismatch = None
            for pi in itertools.permutations(range(1, n+1)):
                p = pcost(pi, M); c = formula_cost(pi)
                if p < INF: acc += 1
                if c is None:
                    if p < INF:
                        acc_nonsep += 1
                        examples.setdefault((M, 'accepts_nonsep'), ''.join(map(str, pi)))
                    continue
                sep_total += 1
                if (p == 0) != av213(pi): zero_eq_av213 = False
                if p == c: eq_c += 1
                else:
                    if first_mismatch is None: first_mismatch = (''.join(map(str, pi)), c, p)
                if p <= c: le_c += 1
                if p >= c: ge_c += 1
            res[M] = dict(accepted=acc, accepted_nonseparable=acc_nonsep, cost0_equals_Av213=zero_eq_av213,
                          sep=sep_total, p_eq_c=eq_c, p_le_c=le_c, p_ge_c=ge_c, first_mismatch=first_mismatch)
        out[n] = res
        print('n=%d' % n)
        for M in machines: print('  ', M, res[M], flush=True)
    print('p_M1(2314) =', pcost((2,3,1,4), 'M1'), ' c(2314) =', formula_cost((2,3,1,4)))
    print('p_M2a(2413) =', pcost((2,4,1,3), 'M2a'), ' p_M2a(3142) =', pcost((3,1,4,2), 'M2a'))
    os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out'), exist_ok=True)
    json.dump({str(k): v for k, v in out.items()}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'r2_processors.json'), 'w'), indent=1)

if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
