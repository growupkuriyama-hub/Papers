#!/usr/bin/env python3
"""Finite checks: certificate reuse and first-repeat update (Paper 11)."""
from collections import defaultdict, deque
from itertools import combinations, product

def subsets(xs):
    xs = tuple(sorted(xs))
    for k in range(len(xs)+1):
        yield from combinations(xs, k)

def distribution(language):
    d = defaultdict(set)
    for w in language:
        for i in range(len(w)+1):
            for j in range(i, len(w)+1):
                d[w[i:j]].add((w[:i], w[j:]))
    return d

def words(start, rules):
    d = defaultdict(set)
    while True:
        before = sum(map(len, d.values()))
        for X, rhs in rules:
            d[X].update(map(''.join, product(*(d[z] if z.isupper() else [z] for z in rhs))))
        if before == sum(map(len, d.values())):
            return d, set().union(*(d[X] for X in start))

def certificate(start, rules, omega):
    context = {X: ('','') for X in start}
    queue = deque(start)
    literal = lambda z: omega[z] if z.isupper() else z
    while queue:
        X = queue.popleft()
        u,v = context[X]
        for Y,rhs in rules:
            if X != Y: continue
            for j,Z in enumerate(rhs):
                if Z.isupper() and Z not in context:
                    context[Z] = (u+''.join(map(literal,rhs[:j])),
                                  ''.join(map(literal,rhs[j+1:]))+v)
                    queue.append(Z)
    sample = {omega[X] for X in start} | {
        context[X][0]+''.join(map(literal, rhs))+context[X][1]
        for X,rhs in rules}
    assert all(u+omega[X]+v in sample for X,(u,v) in context.items())
    return sample

def reconstruct(data, typ, bound):
    d = distribution(data)
    roots = {x:x for x in d}
    def rt(x):
        while roots[x]!=x: x=roots[x]
        return x
    for x,y in combinations(d, 2):
        if typ(x)==typ(y) and d[x] & d[y]:
            roots[rt(x)] = rt(y)
    z = {rt(x):set() for x in d}
    for x in d:
        if len(x)<=1: z[rt(x)].add(x)
    binary = {(rt(w),rt(w[:i]),rt(w[i:])) for w in d for i in range(len(w)+1)}
    while True:
        before = sum(map(len,z.values()))
        for X,Y,Z in binary:
            z[X].update(a+b for a,b in product(z[Y],z[Z]) if len(a+b)<=bound)
        if before==sum(map(len,z.values())):
            return set().union(*(z[rt(w)] for w in data))

def check(start, grammar, typ, overrides=None):
    y, language = words(start, grammar)
    d = distribution(language)
    assert all(len({typ(w) for w in ys})==1 for ys in y.values())
    assert all(typ(x)!=typ(w) or not (d[x]&d[w]) or d[x]==d[w] for x,w in combinations(d,2))
    o = {X:min(ys, key=lambda w:(len(w),w)) for X,ys in y.items()}
    o.update(overrides or {})
    assert all(typ(w)==typ(x) and d[w]==d[x] for X,w in o.items() for x in y[X])
    samp = certificate(start, grammar, o)
    assert samp <= language
    nt = len(y)
    tau = max(1, *(map(len,o.values())))
    assert len(samp)<=len(start)+len(grammar)
    assert sum(max(1,len(w)) for w in samp)<=(nt+len(grammar))*(nt+1)*tau
    n=0
    for extra in subsets(language-samp):
        assert reconstruct(samp | set(extra), typ, max(map(len,language))+2)==language
        n+=1
    return len(language),len(samp),n

def learner_tests():
    checked, locked, mutant_failed = 0, 0, 0
    target=frozenset('abc')
    data_sets=sorted(map(frozenset,subsets(target)), key=lambda d:(len(d),tuple(sorted(d))))
    out_options=[[d|frozenset(extra) for extra in subsets(target-d)] for d in data_sets]
    for outputs in product(*out_options):
        if outputs[0]: continue
        h=dict(zip(data_sets, outputs))
        if not all(h[d]<=h[e] for d in data_sets for e in data_sets if d<=e): continue
        def run(seq, always_repeat=False):
            D, stored, spent=frozenset(),frozenset(),False
            states=[]
            for a in seq:
                found=a in D
                if a not in h[stored] or (found and (always_repeat or not spent)):
                    stored=D|{a}
                D=D|{a}
                spent=spent or found
                assert D<=h[stored]<=target
                states.append(stored)
            return states
        for prefix in product(sorted(target), repeat=4):
            chain=run(prefix+tuple(sorted(target))*2)
            assert h[chain[-1]]==target and len(set(chain[-3:]))==1
            checked+=1
        for F in data_sets:
            if h[F]!=target: continue
            sigma=tuple(sorted(F))+(min(F),)
            for tail in product(sorted(target), repeat=3):
                states=run(sigma+tail)
                assert h[states[len(sigma)-1]]==target and len(set(states[len(sigma)-1:]))==1
                bad=run(sigma+tail, True)
                mutant_failed+=len(set(bad[len(sigma)-1:]))>1
                locked+=1
    assert mutant_failed>0
    return checked,locked,mutant_failed

if __name__=='__main__':
    counts=[
        check(['S'],[('S',('A','B')),('A',('a',)),('A',('d',)),('B',('b',)),('B',('c',))],
              lambda w:min(4,len(w))),
        check(['S','E'],[('S',('U',)),('U',('A','B')),('U',('B','A')),('A',('a',)),('B',('b',)),('E',())],
              lambda w:(min(4,len(w)),frozenset(w))),
        check(['S'],[('S',('A','A')),('A',('a',))],lambda w:min(4,len(w))),
        check(['E'],[('E',())],lambda w:min(4,len(w))),
        check(['S'],[('S',('X',)),('S',('Y',)),('X',('x',)),('Y',('A','A')),('A',('a',))],
              lambda w:int(bool(w)), {'Y':'x'}),
    ]
    print('language size, certificate size, supersets checked:',counts)
    print('convergence orders; locks/extensions; repeated-trigger mutant violations:',learner_tests())
