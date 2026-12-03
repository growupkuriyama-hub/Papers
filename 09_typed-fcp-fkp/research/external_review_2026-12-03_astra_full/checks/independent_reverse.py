"""Exact finite incidence index; token tuples keep indexed terminals distinct."""
from collections import defaultdict
from itertools import product


def index(language):
    contexts, fillers = defaultdict(set), defaultdict(set)
    for w in language:
        for i in range(len(w) + 1):
            for j in range(i, len(w) + 1):
                c, x = (w[:i], w[j:]), w[i:j]
                contexts[x].add(c)
                fillers[c].add(x)
    return contexts, fillers


def closure(cs, fillers):
    # None denotes the infinite top, as distinct from the empty extension.
    return set.intersection(*(fillers[c] for c in cs)) if cs else None


def levels(letter, prefix, n):
    out = [{(letter,), (prefix + '0',)}]
    for i in range(1, n + 1):
        out.append({x + y for x in out[-1] for y in out[-1]} | {(prefix + str(i),)})
    return out


def split(n):
    p, q, r, s = (levels(a, b, n) for a, b in [('a','p'),('a','q'),('b','r'),('b','s')])
    a1,a2,k1,k2 = ((v,) for v in ('a1','a2','k1','k2'))
    A,C = {a1,a2},{k1,k2}
    x,z = ('a',)*(2**n),('b',)*(2**n)
    lang = {a+k for a in A for k in C}
    for X, k in [(p,k1),(q,k2)]:
        lang.update(w+k for w in X[n])
    for X, a in [(r,a1),(s,a2)]:
        lang.update(a+w for w in X[n])
    ctx,fill = index(lang)
    for X, pre, extra in [(p,'p',A),(q,'q',A),(r,'r',C),(s,'s',C)]:
        for i in range(n+1):
            assert closure(ctx[(pre+str(i),)],fill) == X[i] | (extra if i==n else set())
    for pair, bad, unique in [(A,x,((),z)),(C,z,(x,()))]:
        common = set.intersection(*(ctx[t] for t in pair))
        assert len(common)==3 and closure(common,fill)==pair
        assert {c for c in common if bad not in fill[c]}=={unique}
        assert all(ctx[t]!=common for t in pair)
    assert closure(ctx[a1+k1],fill)==lang
    assert fill[(a1,())] & fill[(a2,())] == C | {z}
    print(f'V n={n} words={len(lang)} rejecting length={2**n}')


def principals():
    words = [w for k in range(3) for w in product('ab',repeat=k)]
    for mask in range(1,1<<len(words)):
        lang = {w for j,w in enumerate(words) if mask>>j&1}
        # Listing grammar, K_S = L. Boundary case rho=0 included.
        rho = max(map(len,lang))
        bound = 2*rho*max(1,rho)
        ctx, fill = index(lang)
        for t in words+[('never',)]:
            short = {c for c in ctx[t] if sum(map(len,c))<=bound}
            assert closure(short,fill)==closure(ctx[t],fill)
    print('principal identity: 127 finite targets, absent factors and epsilon included')


if __name__ == '__main__':
    principals()
    for n in (1,2,3):
        split(n)
