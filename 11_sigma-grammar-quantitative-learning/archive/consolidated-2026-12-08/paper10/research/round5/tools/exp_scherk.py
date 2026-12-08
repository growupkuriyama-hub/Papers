"""Scherk-type inequality for quasigroups: for all X, Y subsets of B and (b1,b2) in X x Y such that
g(b1,b2) has a unique representation g(x,y) with (x,y) in X x Y, check |g(X x Y)| >= |X| + |Y| - 1."""
import sys, os, json, time, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from latin import latin_squares, jm_random
def scherk_fail(t, n):
    subsets = [frozenset(c) for r in range(1, n + 1) for c in itertools.combinations(range(n), r)]
    for X in subsets:
        for Y in subsets:
            prod = {}
            for x in X:
                for y in Y: prod.setdefault(t[x][y], []).append((x, y))
            if any(len(v) == 1 for v in prod.values()) and len(prod) < len(X) + len(Y) - 1:
                return (sorted(X), sorted(Y))
    return None
if __name__ == "__main__":
  n = int(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 0
  rng = random.Random(77 + n)
  src = latin_squares(n) if N == 0 else (jm_random(n, 50 * n * n, rng) for _ in range(N))
  cnt = {'checked': 0, 'fail': 0}; ex = []; t0 = time.time()
  for t in src:
      cnt['checked'] += 1
      f = scherk_fail(t, n)
      if f: cnt['fail'] += 1; ex.append((t, f)) if len(ex) < 5 else None
  print('n', n, cnt, 'examples', ex[:2], '(%.0fs)' % (time.time() - t0))
  json.dump({'n': n, 'counts': cnt, 'examples': ex}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'scherk_%d.json' % n), 'w'))
