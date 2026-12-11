"""Finite regressions for paper 11, proof exploration entries 3 and 4."""
from functools import lru_cache
from itertools import combinations, product
import argparse


@lru_cache(None)
def words(n):
    if n == 0:
        return ('l',)
    prev = words(n - 1)
    return tuple('b'+x+y+'b' for x,y in product(prev, repeat=2)) + tuple('c'+x+'c' for x in prev)


def limit(x,y):
    return next((i for i,(a,b) in enumerate(zip(x,y)) if a != b), min(len(x), len(y)))


def codec(w_1,w_2,xi):
    assert w_1+w_2 != w_2+w_1
    ell = (len(w_2)+len(w_1)-1)//len(w_1)+2
    a,b = w_1*ell+w_2, w_2+w_1*ell
    d,t = len(a),len(xi)
    assert all(a != a[:i]*(d//i) for i in range(1,d) if d%i == 0)
    core = a*(t+8)
    head = b+core+b
    tags = (a+a,a+b,b+a)
    middles = (a*t,a*t,xi*d)
    c = {letter:head+p+j+p for letter,p,j in zip('lbc',tags,middles)}
    return c,core,d,len(head)+2*d


def locate(word,factor):
    at = word.find(factor)
    while at != -1:
        yield at
        at = word.find(factor,at+1)


def coding():
    instances = [('a','b','c'), ('ab','ba','aa'), ('aa','ab','baba'),
                 ('ab','baba','abaab'), ('aba','baab','ababaabab')]
    core_checks = cut_checks = exchanges = 0
    for instance,(w_1,w_2,xi) in enumerate(instances):
        c,core,d,k_0 = codec(w_1,w_2,xi)
        k = len(c['l'])
        assert len({b[:k_0+1] for b in c.values()}) == 3
        assert len({b[k_0:] for b in c.values()}) == 3
        for size in range(1,5):
            for letters in product('lbc',repeat=size):
                whole = ''.join(c[a] for a in letters)
                assert tuple(locate(whole,core)) == tuple(range(d,len(whole),k))
                core_checks += 1
        for depth in (0,1,2):
            language = {''.join(c[a] for a in x):x for x in words(depth)}
            for first,second in combinations(language,2):
                pre = limit(first,second)
                post = limit(first[::-1],second[::-1])
                # Exhaust the worked example. In larger codes, restrict the
                # cuts to aligned, token, adjacent-to-token and maximal
                # exterior lengths, while still checking every occurrence.
                def exterior_cuts(maximum, from_right=False):
                    if instance == 0:
                        return range(maximum+1)
                    sign = -1 if from_right else 1
                    return (z for z in range(maximum+1)
                            if (sign*z)%k in {0,1,k-1,k_0-1,k_0,k_0+1}
                            or z in {0,maximum})
                for i in exterior_cuts(pre):
                    for j in exterior_cuts(min(post,len(first)-i,len(second)-i),True):
                        lhs,rhs=first[i:len(first)-j],second[i:len(second)-j]
                        if lhs == rhs:
                            continue
                        n_l = (len(first)-j-k_0+k-1)//k-(i-k_0+k-1)//k
                        n_r = (len(second)-j-k_0+k-1)//k-(i-k_0+k-1)//k
                        assert n_l>=2 and n_r>=2
                        cut_checks += 1
                        for x,y in ((lhs,rhs),(rhs,lhs)):
                            for target in language:
                                for at in locate(target,x):
                                    assert (at-i)%k == 0
                                    assert target[:at]+y+target[at+len(x):] in language
                                    exchanges += 1
    c,core,d,k_0 = codec('a','b','c')
    k = len(c['l'])
    assert 3*k+53-58==187 and 10*k==640 and k_0==52
    print(f'No.3: {core_checks} core scans, {cut_checks} nontrivial shared cuts, {exchanges} physical exchanges')


def step(s,l):
    if not s:
        return None
    (key,i),*tail=s
    tail=tuple(tail)
    if key=='X':
        if i==0:
            return tail if l=='l' else None
        if l in 'bc':
            return (('X',i-1),)*(2 if l=='b' else 1)+((l,i),)+tail
        return None
    return tail if key==l else None


def parser():
    for n in range(4):
        initial=(('X',n),)
        cache={}
        def visit(s):
            if s in cache:
                return cache[s]
            paths={('',s)}
            for a in 'lbc':
                t=step(s,a)
                if t is not None:
                    paths.update((a+x,u) for x,u in visit(t))
            cache[s]=paths
            return paths
        assert {x for x,t in visit(initial) if t==()}==set(words(n))
        for a in 'lbc':
            destinations=[step(s,a) for s in cache if step(s,a) is not None]
            assert len(destinations)==len(set(destinations))
        actions={}
        groups={}
        for s,paths in cache.items():
            for x,t in paths:
                actions.setdefault(x,{})[s]=t
                groups.setdefault((s,t),set()).add(x)
        for group in groups.values():
            x=next(iter(group))
            assert len(group)==1 or all(len(set(y))>=2 for y in group)
            assert all(actions[x]==actions[y] for y in group)
        for i in range(n+1):
            for x in words(i):
                assert actions[x]=={s:s[1:] for s in cache if s and s[0]==('X',i)}
        print(f'No.4 n={n}: {len(cache)} stacks, {sum(map(len,groups.values()))} labelled paths, {len(groups)} endpoint pairs')


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('entry',choices=('3','4'),nargs='?')
    arg=cli.parse_args()
    if arg.entry in (None,'3'):
        coding()
    if arg.entry in (None,'4'):
        parser()
