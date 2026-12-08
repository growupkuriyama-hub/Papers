"""Export translation traces for the pinned three-element certificate corpus."""
import gzip
import itertools
import json
import sys
from collections import Counter
from pathlib import Path

B = range(3)
IDENTITY = tuple(B)

def traces(f):
    generators = [tuple(f[3*p+x] for x in B) for p in B]
    generators += [tuple(f[3*x+p] for x in B) for p in B]
    queue, reached = [IDENTITY], {IDENTITY: 0}
    for t in queue:
        for c, g in enumerate(generators, 1):
            w = tuple(g[x] for x in t)
            if w not in reached:
                reached[w] = c + 7 * reached[t]
                queue.append(w)
    return reached

def rows(path):
    with gzip.open(path, 'rt', encoding='utf-8') as stream:
        operations = itertools.product(B, repeat=9)
        for i, (raw, f) in enumerate(zip(stream, operations, strict=True)):
            number, cert = json.loads(raw)
            assert number == i
            if cert[0] in ('absolute', 'relative'):
                kind, support, rare, l, r, out = cert
                ts = traces(f)
                yield i, sum(1<<p for p in support), rare, ts[tuple(l)], ts[tuple(r)], ts[tuple(out)]

if __name__ == '__main__':
    rr = list(rows(Path(sys.argv[1])))
    print(Counter(r[1] for r in rr))
    print('maximum packed translation trace', max(max(r[3:]) for r in rr))
    if len(sys.argv)>2:
        Path(sys.argv[2]).write_text('\n'.join(' '.join(map(str,r)) for r in rr)+'\n')
