"""Finite controls, separate from the proofs of the sentinel classification."""

from collections import defaultdict
from itertools import permutations, product
from math import gcd
from random import Random


def arithmetic(rng):
    controls = set()
    for _ in range(24000):
        length_y = rng.randrange(2, 35)
        starts = [rng.randrange(110)]
        for i in range(rng.randrange(4, 11)):
            starts.append(starts[-1] + length_y + rng.randrange(120))
        first, inner, later, last = starts[0], starts[1], starts[-2], starts[-1]
        d0 = min(y - x for x, y in zip(starts, starts[1:]))
        d = gcd(*(y - starts[0] for y in starts[1:]))
        gap = d0 - length_y
        i, j = rng.randrange(first + length_y, inner + 1), rng.randrange(
            later + length_y, last + 1)
        p, q = i - first - length_y, last - j
        l, r = inner - i, j - inner - length_y

        def retain(value):
            return value if value < gap else gap + (value - gap) % d

        p1, q1 = retain(p), retain(q)
        a, b = p1 + l, q1 + r
        assert 0 <= p1 < gap+d and 0 <= q1 < gap+d
        assert (p-p1) % d == (q-q1) % d == 0
        assert a >= gap and b >= gap and (a-gap) % d == (b-gap) % d == 0
        value = a+b-2*gap+3*d0
        assert value % d == 0
        assert value == (j-i) + p1 + q1 + length_y + d0
        assert value <= (j-i) + 6*d0
        controls.add(d < d0)
    assert controls == {True, False}
    starts, length_y = [0, 15, 42, 62, 105], 5
    d0, d = min(y-x for x,y in zip(starts,starts[1:])), gcd(*starts)
    # The last gap from the third seed has the right residue modulo the gcd,
    # but not modulo the smallest realized distance. Keep these parameters apart.
    gap = d0-length_y
    tail_gap = starts[-1] - starts[2] - length_y
    assert (tail_gap-gap) % d == 0 and (tail_gap-gap) % d0 != 0
    print("sentinel arithmetic: 24000 tests; replacing gcd by minimum distance fails")


def marking(rng):
    # Test only the marking geometry, not grammar upper bounds.
    trees, pieces = 0, 0
    for _ in range(600):
        n = rng.randrange(8, 16)
        scheme = [(rng.randrange(i), rng.randrange(i)) for i in range(1,n)]
        def walk(label, path=()):
            yield label, path
            if label:
                for j, v in enumerate(scheme[label-1]):
                    yield from walk(v,path+(j,))
        nodes = list(walk(n-1))
        seed_labels = {v for v in range(n-1) if rng.randrange(3)==0}
        seeds = []
        def visit(label,path=()):
            if label in seed_labels:
                seeds.append((label,path))
            elif label:
                for j,v in enumerate(scheme[label-1]):
                    visit(v,path+(j,))
        visit(n-1)
        if not seeds:
            continue
        trees += 1
        by_label = defaultdict(list)
        for v,p in seeds:
            by_label[v].append(p)
        marks = {q for positions in by_label.values() for q in (positions[0],positions[-1])}
        skeleton = {q[:i] for q in marks for i in range(len(q)+1)}
        for _,p in nodes:
            if not p or p in skeleton or p[:-1] not in skeleton or any(
                p[:len(q)]==q for q in marks):
                continue
            pieces += 1
            for v,q in seeds:
                if q[:len(p)] == p:
                    first,last = by_label[v][0],by_label[v][-1]
                    assert first < p < last
                    assert first[:len(p)] != p and last[:len(p)] != p
    assert trees > 400 and pieces > 300
    print(f"extremal marks: {trees} trees with seeds, {pieces} off-path pieces")


def compose(p,q):
    return tuple(p[q[i]] for i in range(len(p)))


def rectangular_controls(rng):
    group = tuple(permutations(range(3)))
    one = (0, 1, 2)
    k = (0,one,0)

    def times(x,y):
        return x[0],compose(x[1],y[1]),y[2]

    for _ in range(5100):
        x = rng.choice(group)
        y = tuple(x.index(i) for i in range(3))
        first = (rng.randrange(3),x,rng.randrange(3))
        last = (rng.randrange(3),y,rng.randrange(3))
        middle = times(first,last)
        assert times(times(k,middle),k)==k
    assert times(k,(1,one,2)) != k
    assert times((1,one,2),k) != k
    assert times(times(k,(2,(0,2,1),2)),k) != k
    print("rectangular S3: 5100 two-sentinel tests; one sentinel or wrong group fails")


P = ((0,0),(0,1))
RESET = {'b': (0,0,0), 'c': (1,0,1)}


def raw(word):
    value = None  # fresh identity
    for letter in word:
        if letter == 'a':
            continue
        i,g,c = RESET[letter]
        if value is None:
            value = (i,g,c)
        else:
            r,h,d = value
            value = (r,h ^ P[d][i] ^ g,c)
    return value


def nonrectangular():
    pairs = tuple(product('bc',repeat=2))
    maps = 0
    for mask in range(16):
        edges = [e for i,e in enumerate(pairs) if (mask >> i) & 1]
        possible = [(u,v) for u0,u1,v0,v1 in product((0,1),repeat=4)
                    for u,v in [({'b':u0,'c':u1},{'b':v0,'c':v1})]
                    if all(P[RESET[b][2]][RESET[c][0]] == v[b]^u[c]
                           for b,c in edges)]
        assert bool(possible) == (mask != 15)
        for u,v in possible:
            for size in range(1,9):
                for seq in product('bc',repeat=size):
                    if not all(pair in edges for pair in zip(seq,seq[1:])):
                        continue
                    b,c = seq[0],seq[-1]
                    total = 0
                    for symbol in seq:
                        total ^= u[symbol]^RESET[symbol][1]^v[symbol]
                    assert raw('a'+'aa'.join(seq)+'a') == (
                        RESET[b][0],u[b]^total^v[c],RESET[c][2])
                    if total == 0 and (c,b) in edges:
                        assert raw(''.join(seq)*2) == raw(''.join(seq))
                    maps += 1
    assert len({raw(''.join(seq)) for i in range(7)
                for seq in product('abc',repeat=i)}) == 9
    # An unrepeatable hard word (avoiding cc) need not be idempotent.
    assert raw('aca') != raw('acaaca')
    print(f"nonrectangular C2: all 16 transition graphs, {maps} cochain checks; "
          "the full graph fails factorability")


def clash(lang):
    dist = defaultdict(set)
    for w in lang:
        for l in range(len(w)):
            for r in range(l+1,len(w)+1):
                dist[w[l:r]].add((w[:l],w[r:]))
    seen = {}
    for w, contexts in sorted(dist.items()):
        t = raw(w)
        for context in sorted(contexts):
            old = seen.setdefault((t,context),w)
            if dist[old] != contexts:
                return old,w,context
    return None


def finite_search():
    assert clash({'a'*7}) is None
    bad = good = 0
    witness = None
    for n in range(1,5):
        for reset in product('bc',repeat=n):
            lang={'a'}
            for letter in reset:
                lang = {x+y for x,y in product(lang,repeat=2)} | {letter}
            c = clash(lang)
            if c is None:
                good += 1
            else:
                bad += 1
                witness = witness or (''.join(reset),c)
    assert good+bad==30 and bad>0 and witness
    print(f"simple nonrectangular doubling grammars: {good} substitutable, "
          f"{bad} refuted within the finite search; first clash {witness!r}")


if __name__ == '__main__':
    rng=Random(20261208)
    arithmetic(rng)
    marking(rng)
    rectangular_controls(rng)
    nonrectangular()
    finite_search()
