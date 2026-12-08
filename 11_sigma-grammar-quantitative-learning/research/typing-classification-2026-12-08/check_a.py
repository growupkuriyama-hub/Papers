"""Independent finite checks for A, not a proof. Python standard library only."""
from itertools import combinations, product
from random import Random

RNG = Random(20261208)


def words(n):
    w = {'u'}
    for _ in range(n):
        w = {f'b{x}{y}b' for x in w for y in w} | {f'c{x}c' for x in w}
    return sorted(w)


def substrings(haystack, needle):
    start = 0
    while start <= len(haystack):
        start = haystack.find(needle, start)
        if start == -1:
            break
        yield start
        start += 1


def codes(X, Y, T):
    assert X + Y != Y + X
    h = (len(Y) + 3 * len(X) - 1) // len(X)
    A, B = X * h + Y, Y + X * h
    d, t = len(A), len(T)
    k = t + 8
    core = A * k
    marker = B + core + B
    code = {token: marker + tag + middle + tag
            for token, tag, middle in zip('ubc', (A+A, A+B, B+A), (A*t, A*t, T*d))}
    return code, d, core


def primitive(w):
    return not any(len(w) % j == 0 and w[:j] * (len(w)//j) == w for j in range(1,len(w)))


def marker_trial():
    samples = [''.join(chars) for i in (1,2,3) for chars in product('ab',repeat=i)]
    checked = 0
    for X, Y in product(samples, repeat=2):
        if X + Y == Y + X:
            continue
        for T in [X, Y, 'aaaa', 'ababa', 'cab', 'c']:
            code, d, core = codes(X,Y,T)
            assert primitive(core[:d])
            D, = {len(v) for v in code.values()}
            off = len(core) + 4*d
            assert len({v[:off+1] for v in code.values()}) == 3
            assert len({v[off:] for v in code.values()}) == 3
            for seq in product('ubc', repeat=3):
                s = ''.join(code[z] for z in seq)
                assert list(substrings(s, core)) == [d + j*D for j in range(len(seq))]
                checked += 1
    return checked


def move(stack, c):
    if not stack:
        return None
    (i,k), *tail = stack
    tail = tuple(tail)
    if k:
        return tail if c == k else None
    if not i:
        return tail if c == 'u' else None
    child = ((i-1,''),)
    if c == 'b':
        return child + child + ((i,'b'),) + tail
    if c == 'c':
        return child + ((i,'c'),) + tail
    return None


def check_parser(n):
    start = ((n,''),)
    reached, frontier = {start}, [start]
    inverse = {}
    for x in frontier:
        for c in 'ubc':
            y = move(x,c)
            if y is not None:
                assert inverse.setdefault((c,y),x) == x
                if y not in reached:
                    reached.add(y)
                    frontier.append(y)
    names = {}
    for w in words(n):
        stack = start
        path = [start]
        for c in w:
            stack = move(stack,c)
            assert stack is not None
            path.append(stack)
        assert not stack
        for i in range(len(w)+1):
            for j in range(i,len(w)+1):
                names.setdefault((path[i],path[j]),set()).add(w[i:j])
    checks = 0
    for variants in names.values():
        assert all(len(set(v)) > 1 for v in variants) or len(variants) == 1
        actual = None
        for v in variants:
            outputs = []
            for x in frontier:
                for c in v:
                    x = move(x,c)
                    if x is None:
                        break
                outputs.append(x)
            if actual is None:
                actual = outputs
            assert outputs == actual
            checks += 1
    return checks


def common_context_tests(lang, samples=None, typed=False, *, expect=True):
    lang = tuple(sorted(set(lang)))
    valid = set(lang)
    checked = 0
    for u,v in combinations(lang,2):
        p = 0
        z = min(len(u),len(v))
        while p < z and u[p] == v[p]:
            p += 1
        q = 0
        while q < z and u[-1-q] == v[-1-q]:
            q += 1
        if samples is None:
            cuts = ((i,j) for i in range(p+1) for j in range(min(q,z-i)+1))
        else:
            cuts = [(0,0),(p,min(q,z-p))]
            for _ in range(samples):
                i = RNG.randrange(p+1)
                cuts.append((i,RNG.randrange(min(q,z-i)+1)))
        for i,j in cuts:
            x,y = u[i:len(u)-j],v[i:len(v)-j]
            if x == y or (typed and ('c' in x) != ('c' in y)):
                continue
            checked += 1
            for a,b in ((x,y),(y,x)):
                for w in lang:
                    for s in substrings(w,a):
                        if w[:s]+b+w[s+len(a):] not in valid:
                            if expect:
                                raise AssertionError((u,v,i,j,a,b,w,s))
                            return checked,(u,v,a,b,w,s)
    if not expect:
        return checked,None
    return checked


def encode(n, code):
    return [''.join(code[c] for c in w) for w in words(n)]


def main():
    print('designated markers:', marker_trial(), 'coded triples')
    print('logical stack path variants (n=0..3):', [check_parser(n) for n in range(4)])
    c, _, _ = codes('a','b','c')
    w2 = encode(2,c)
    print('W2 every shared physical cut and all replacement occurrences:', common_context_tests(w2))
    reduced = [w for w in w2 if 'c' in w]
    assert len(w2) == len(reduced) + 1
    print('W2 after zero-fibre filtering, every typed shared cut:', common_context_tests(reduced,typed=True))
    c2, _, _ = codes('ab','aba','cac')
    print('W3 fixed-seed shared physical cuts and all replacement occurrences:',
          common_context_tests(encode(3,c2), samples=20))
    weak = [''.join(p) for p in product('ab',repeat=3)]
    negative = None
    for C in combinations(weak,3):
        n, bad = common_context_tests(encode(2,dict(zip('ubc',C))),expect=False)
        if bad is not None:
            negative = C,n,bad
            break
    assert negative is not None
    print('negative control, injective equal lengths without guarded synchronization:', repr(negative))


if __name__ == '__main__':
    main()
