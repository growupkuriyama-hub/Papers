"""Exact weighted spine-automaton census; bounded counts are a separate DP."""
import argparse
import csv
import gzip
import heapq
import io
import itertools as it
import json
from collections import Counter
from functools import lru_cache

def comp(a, b):
    return tuple(a[x] for x in b)

def canonical(k, us, f, cs):
    def ren(p):
        inv = tuple(p.index(i) for i in range(k))
        return (tuple(sorted(tuple(p[u[i]] for i in inv) for u in us)),
                tuple(p[f[i*k+j]] for i in inv for j in inv) if f else (),
                tuple(sorted(p[c] for c in cs)))
    return min(ren(p) for p in it.permutations(range(k)))

def signature(k, u, b, c):
    maps = tuple(it.product(range(k), repeat=k))
    for us in it.combinations_with_replacement(maps, u):
        for f in it.product(range(k), repeat=k*k*b):
            for cs in it.combinations_with_replacement(range(k), c):
                key = us, f, cs
                if key == canonical(k, *key):
                    yield key

def grammar(k, us, f, cs):
    rules = [(v, i, ()) for i, v in enumerate(cs)]
    for i, u in enumerate(us):
        rules += [(u[x], i+len(cs), (x,)) for x in range(k)]
    if f:
        rules += [(f[x*k+y], len(cs)+len(us), (x,y))
                  for x in range(k) for y in range(k)]
    return rules

def ground(k, rules):
    # Ordered least two trees per state via bottom-up relaxation.
    tops = [[] for _ in range(k)]
    while True:
        new = [set(row) for row in tops]
        for v, a, rhs in rules:
            for ch in it.product(*(tops[x] for x in rhs)):
                new[v].add((1+sum(s for s,_ in ch), (a,tuple(t for _,t in ch))))
        new = [sorted(row)[:2] for row in new]
        if new == tops:
            return tops
        tops = new

def ground_counts(k, rules, N):
    tab = [[0]*(N+1) for _ in range(k)]
    for n in range(1, N+1):
        for v, _, rhs in rules:
            if not rhs:
                tab[v][n] += n == 1
            elif len(rhs) == 1:
                tab[v][n] += tab[rhs[0]][n-1]
            else:
                x,y = rhs
                tab[v][n] += sum(tab[x][i]*tab[y][n-1-i] for i in range(1,n-1))
    return tab

def search(k, alphabet, root=()):
    # phase -1 means a mismatch with the primitive period has occurred.
    ident = tuple(range(k))
    best = {}
    heap = [(0, (), ident, 0, False)]
    while heap:
        cost, word, state, phase, positive = heapq.heappop(heap)
        key = state, phase, positive
        if key in best:
            continue
        best[key] = (cost,word)
        for i,(weight,g,_) in enumerate(alphabet):
            nxt = 0
            if root:
                nxt = ((phase+1)%len(root) if phase >= 0 and i == root[phase]
                       else -1)
            item = (comp(state,g), nxt, True)
            if item not in best:
                heapq.heappush(heap,(cost+weight,word+(i,),*item))
    return best

def primitive(p):
    return next(p[:n] for n in range(1,len(p)+1)
                if len(p)%n == 0 and p == p[:n]*(len(p)//n))

def analyze(k, us, f, cs, N):
    rules = grammar(k, us, f, cs)
    gt = ground(k, rules)
    if not all(gt):
        return
    alph = [(1,u,(len(cs)+i,0,None)) for i,u in enumerate(us)]
    weighted = Counter((1,u) for u in us)
    if f:
        lab = len(cs)+len(us)
        gc = ground_counts(k,rules,N)
        for side in (0,1):
            for v in range(k):
                m = tuple(f[x*k+v] if side==0 else f[v*k+x] for x in range(k))
                alph += [(1+s,m,(lab,side,t)) for s,t in gt[v]]
                weighted.update({(1+s,m):gc[v][s] for s in range(1,N) if gc[v][s]})
    best = searches(k, tuple((w,m) for w,m,_ in alph))
    S = sorted(state for state, phase, pos in best if pos)
    I = [g for g in S if comp(g,g)==g]
    es = {e:[z for z in I if z!=e and comp(e,z)==comp(z,e)==z] for e in I}
    es = {e:zs for e,zs in es.items() if zs}
    if not es:
        return S, 'LG', []
    dp = [Counter() for _ in range(N+1)]
    dp[0][tuple(range(k))] = 1
    for n in range(1,N+1):
        for (s,m),c in weighted.items():
            if s <= n:
                for a,nc in dp[n-s].items():
                    dp[n][comp(a,m)] += c*nc
    def unpack(pair):
        s,p = pair
        return [s,[alph[i][2] for i in p]]
    out = []
    for e,zs in es.items():
        mp = best[e,0,True]
        root = primitive(mp[1])
        prod = searches(k, tuple((w,m) for w,m,_ in alph),root)
        mq = min((v for (m,j,p),v in prod.items() if m==e and j!=0 and p),
                 default=None)
        out.append(dict(e=e, p=unpack(mp), q=unpack(mq) if mq else None,
                        counts=[dp[n][e] for n in range(1,N+1)],
                        resets=[dict(z=z, code=unpack(best[z,0,True]),
                                     anchors=[(x,gt[x][0][1])
                                              for x in sorted(set(e)) if z[x]!=x])
                                for z in zs]))
    return S, ('neutral-code' if any(r['q'] for r in out) else 'cyclic'), out

@lru_cache(maxsize=8192)
def searches(k, weights, root=()):
    return search(k, tuple((w,m,None) for w,m in weights),root)

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--out',default='.')
    p.add_argument('--bound',type=int,default=8)
    p.add_argument('--three-unary',action='store_true')
    args = p.parse_args()
    cases = [(2,u,b,c) for u,b,c in it.product(range(3),range(2),(1,2))]
    cases += [(3,0,1,1)] + ([(3,1,1,1)] if args.three_unary else [])
    for k,u,b,c in cases:
        ct = Counter()
        file = f'{args.out}/{k}-{u}-{b}-{c}.csv.gz'
        with open(file,'wb') as raw, gzip.GzipFile(fileobj=raw,filename='',mode='wb',mtime=0) as gz, io.TextIOWrapper(gz,encoding='utf-8',newline='') as w:
            wr = csv.writer(w)
            wr.writerow(('unary','binary','leaves','orbit_size','S','category','neutral_details'))
            for us,f,cs in signature(k,u,b,c):
                ans = analyze(k,us,f,cs,args.bound)
                if ans is None:
                    continue
                def orbit(p):
                    inv = tuple(p.index(i) for i in range(k))
                    return ((tuple(p[x] for x in cs),),
                            tuple(sorted(tuple(p[a[i]] for i in inv) for a in us)),
                            tuple(p[f[i*k+j]] for i in inv for j in inv) if f else ())
                orbit_size = len({(c1,u1,f1) for p in it.permutations(range(k))
                                  for c1,u1,f1 in [orbit(p)]})
                # Raw census counts keep terminal symbols distinguishable.
                for seq in (us,cs):
                    from math import factorial,prod
                    orbit_size *= factorial(len(seq))//prod(factorial(v) for v in Counter(seq).values())
                S, cat, details = ans
                ct[cat] += 1
                ct['labelled_'+cat] += orbit_size
                wr.writerow([json.dumps(x,separators=(',',':'))
                             for x in (us,f,cs,orbit_size,S,cat,details)])
        print((k,u,b,c),dict(sorted(ct.items())),flush=True)

if __name__ == '__main__':
    main()
