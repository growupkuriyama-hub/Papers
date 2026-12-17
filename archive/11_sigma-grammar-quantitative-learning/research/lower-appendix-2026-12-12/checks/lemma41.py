"""Finite checks for Lemma 4.1 (source parser) as restated in the proposal.

Stack symbols: ('X', i), ('B', i) for closing marker bar-b_i, ('C', i) for bar-c_i.
Stacks are tuples, top first.
"""
import itertools, sys
from collections import defaultdict

def W(n):
    ws = {0: {'l'}}
    for i in range(1, n + 1):
        prev = ws[i - 1]
        ws[i] = {'b' + x + y + 'b' for x in prev for y in prev} | {'c' + x + 'c' for x in prev}
    return ws[n]

def step(a, z):
    if not z:
        return None
    top, rest = z[0], z[1:]
    if top == ('X', 0) and a == 'l':
        return rest
    if top[0] == 'X' and top[1] > 0:
        i = top[1]
        if a == 'b':
            return (('X', i - 1), ('X', i - 1), ('B', i)) + rest
        if a == 'c':
            return (('X', i - 1), ('C', i)) + rest
    if top[0] == 'B' and a == 'b':
        return rest
    if top[0] == 'C' and a == 'c':
        return rest
    return None

def run(w, z):
    for a in w:
        z = step(a, z)
        if z is None:
            return None
    return z

def weight(z):
    return sum(4 ** s[1] if s[0] == 'X' else 1 for s in z)

def frame_lists(j, n):
    """F_j: frame lists at levels j+1..n."""
    if j == n:
        return [()]
    out = []
    for tail in frame_lists(j + 1, n):
        for fr in [(('X', j), ('B', j + 1)), (('B', j + 1),), (('C', j + 1),)]:
            out.append(fr + tail)
    return out

def well_formed(n):
    S = set()
    for j in range(n + 1):
        for F in frame_lists(j, n):
            S.add(F)
            S.add((('X', j),) + F)
    return S

def check(n):
    WF = well_formed(n)
    # closure, weight descent, letterwise injectivity on WF
    for a in 'lbc':
        img = {}
        for z in WF:
            z2 = step(a, z)
            if z2 is None:
                continue
            assert z2 in WF, (a, z, z2)
            assert weight(z2) < weight(z)
            assert z2 not in img, ('not injective', a, z, img.get(z2))
            img[z2] = z
    # reachable subset of WF
    start = (('X', n),)
    seen, todo = {start}, [start]
    while todo:
        z = todo.pop()
        for a in 'lbc':
            z2 = step(a, z)
            if z2 is not None and z2 not in seen:
                seen.add(z2); todo.append(z2)
    assert seen <= WF
    # task words: run_w(Z) defined iff Z = X_i Z', value Z'
    for i in range(n + 1):
        for w in W(i):
            for z in WF:
                r = run(w, z)
                if z and z[0] == ('X', i):
                    assert r == z[1:]
                else:
                    assert r is None, (w, z)
    # language
    Wn = W(n)
    maxlen = max(map(len, Wn))
    if maxlen <= 12:
        for L in range(maxlen + 1):
            for t in itertools.product('lbc', repeat=L):
                w = ''.join(t)
                assert (run(w, start) == ()) == (w in Wn)
    else:
        for w in Wn:
            assert run(w, start) == ()
    # common endpoints on WF (short words)
    words = [''.join(t) for L in range(0, 6 if n <= 3 else 5) for t in itertools.product('lbc', repeat=L)]
    acts = {w: tuple(run(w, z) for z in sorted(WF)) for w in words}
    by_end = defaultdict(list)
    zs = sorted(WF)
    for w in words:
        for k, z in enumerate(zs):
            r = acts[w][k]
            if r is not None:
                by_end[(z, r)].append(w)
    varied = lambda w: len(set(w)) >= 2
    pairs = 0
    for ws in by_end.values():
        for x in ws:
            for y in ws:
                pairs += 1
                assert acts[x] == acts[y], (x, y)
                assert x == y or (varied(x) and varied(y)), (x, y)
    # distributions of factors of W_n
    dist = defaultdict(set)
    for w in Wn:
        for i in range(len(w) + 1):
            for j in range(i, len(w) + 1):
                dist[w[i:j]].add((w[:i], w[j:]))
    ctx = defaultdict(set)
    for x, D in dist.items():
        for c in D:
            ctx[c].add(x)
    for c, xs in ctx.items():
        xs = list(xs)
        for x in xs[1:]:
            assert dist[x] == dist[xs[0]], (x, xs[0])
        for x in xs:
            for y in xs:
                assert x == y or (varied(x) and varied(y))
    # unique c-free word and its length
    cf = [w for w in Wn if 'c' not in w]
    assert len(cf) == 1 and len(cf[0]) == 3 * 2 ** n - 2
    print(f'n={n}: |W_n|={len(Wn)}, well-formed stacks={len(WF)}, reachable={len(seen)}, '
          f'endpoint pairs={pairs}, factors={len(dist)}: OK')

if __name__ == '__main__':
    for n in range(0, int(sys.argv[1]) + 1):
        check(n)
