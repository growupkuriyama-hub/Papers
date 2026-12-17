"""Finite regression checks for the local period proof. Python 3, no packages."""
from itertools import permutations, product, combinations
from math import comb, factorial
from random import Random

rng = Random(20261213)


def mul(a, b):
    return tuple(a[i] for i in b)


group = list(permutations(range(3)))
one = group[0]
sandwich = [[one, group[1]], [group[2], group[4]]]
ideal = list(product(range(2), group, range(2)))
f = 0, one, 0
assert any(mul(g,h) != mul(h,g) for g,h in product(group,repeat=2))


def compose(a, b):
    if a is None:
        return b
    if b is None:
        return a
    i,g,j = a
    k,h,l = b
    return i,mul(mul(g, sandwich[j][k]),h),l


def fold(*xs):
    p = None
    for x in xs:
        p = compose(p,x)
    return p


def simultaneous():
    # Noncommutative Rees matrix semigroup with fresh identity.
    # Factor (i,g,j) as (i,g,0) f (0,1,j) since P[0][0]=1.
    for x in ideal:
        i,g,j = x
        assert fold((i,g,0), f, (0,one,j)) == x
    m = len(group)**2
    for _ in range(1000):
        x = rng.choices(ideal,k=m+1)
        gaps = [rng.choices(ideal+[None], k=m) for _ in range(2)]
        seen = {(f,f):0}
        pair = (f,f)
        for j in range(1,m+1):
            v = (0,one,x[j-1][2])
            u = (*x[j][:2],0)
            pair = tuple(fold(p,f,v,g[j-1],u,f) for p,g in zip(pair,gaps))
            if pair in seen:
                i = seen[pair]
                a,b = [fold(x[i],*(w for z in zip(g[i:j],x[i+1:j+1]) for w in z)) for g in gaps]
                assert a == b
                break
            seen[pair] = j
        else:
            raise AssertionError


def cuts():
    # All orders on six codes, all cuts including the two exteriors.
    words = tuple(''.join(chr(65+i)+str(j) for j in range(1+i%3)) for i in range(6))
    u,v = 'prefix','tail'
    records = {}
    checked = 0
    for order in permutations(range(6)):
        sentence = u+''.join(words[i] for i in order)+v
        cut = {a:('left',a) for a in range(len(u))}
        spans = {}
        at = len(u)
        for j,i in enumerate(order):
            cut[at] = ('boundary',j)
            for r in range(1,len(words[i])):
                cut[at+r] = ('in',i,r)
            spans[i] = at,at+len(words[i])
            at += len(words[i])
        cut[at] = ('boundary',6)
        for r in range(1,len(v)+1):
            cut[at+r] = ('right',r)
        for l,r in combinations(range(len(sentence)+1),2):
            if not 2<=sum(l<=p<r for p,q in spans.values())<=4:
                continue
            inside = [i for i,(p,q) in spans.items() if l<=p and q<=r]
            assert 1<=len(inside)<=4
            lo,hi = spans[inside[0]][0],spans[inside[-1]][1]
            fragments = sentence[l:lo],sentence[hi:r]
            # Equal fragments establish the exchange for every pair in this bucket.
            key = cut[l],cut[r]
            assert records.setdefault(key,fragments)==fragments
            checked += 1
    return checked


def combinatorics():
    for t in range(2,201):
        m = 3*t
        assert 3*comb(m,t-1)>=comb(m,t)
        assert (m+1)*comb(m,t)*4**t>=27**t
        assert all(comb(m,a)>=comb(m,t-1) for a in range(t-1,2*t+1))
        assert all(factorial(a)*factorial(m-a+1)*comb(m,t-1)<=factorial(m)*(m+1)
                   for a in range(t-1,2*t+1))
    for _ in range(50):
        sites = sorted(rng.sample(range(1000000),10000))
        D = min(b-a for a,b in zip(sites,sites[1:]))
        signed, sums = {0}, {0}
        for j in range(6):
            chosen = []
            for x in sites:
                if all(x-y+D not in signed for y in chosen):
                    chosen.append(x)
                if len(chosen)==10:
                    break
            assert len(chosen)==10
            assert all(b-a+D not in signed for a,b in combinations(chosen,2))
            a,b = sorted(rng.sample(chosen,2))
            weight = b-a+D
            signed = {s+k*weight for s in signed for k in [-1,0,1]}
            sums |= {s+weight for s in sums}
            assert len(sums)==2**(j+1)


if __name__=='__main__':
    simultaneous()
    combinatorics()
    print('PASS: 1000 nonabelian interval tests, 199 binomial checks, 50 signed-sum tests,',
          cuts(), 'balanced cuts')
