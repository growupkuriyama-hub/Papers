"""All associative tables on {0..n-1} (labeled semigroups), by backtracking."""
import itertools
def semigroups(n):
    tab = [[None] * n for _ in range(n)]
    cells = [(i, j) for i in range(n) for j in range(n)]
    def consistent():
        for a in range(n):
            for b in range(n):
                ab = tab[a][b]
                if ab is None: continue
                for c in range(n):
                    bc = tab[b][c]
                    if bc is None: continue
                    l = tab[ab][c]; r = tab[a][bc]
                    if l is not None and r is not None and l != r: return False
        return True
    def rec(k):
        if k == len(cells):
            yield tuple(tuple(r) for r in tab); return
        i, j = cells[k]
        for v in range(n):
            tab[i][j] = v
            if consistent(): yield from rec(k + 1)
        tab[i][j] = None
    yield from rec(0)
if __name__ == '__main__':
    for n in (2, 3):
        print(n, sum(1 for _ in semigroups(n)))
