"""Latin squares (quasigroup tables) on {0..n-1}: full enumeration by backtracking, and
uniform-ish random ones by the Jacobson-Matthews Markov chain."""
import random
def latin_squares(n):
    tab = [[None] * n for _ in range(n)]
    def rec(k):
        if k == n * n:
            yield tuple(tuple(r) for r in tab); return
        i, j = divmod(k, n)
        used = {tab[i][c] for c in range(j)} | {tab[r][j] for r in range(i)}
        for v in range(n):
            if v not in used:
                tab[i][j] = v; yield from rec(k + 1)
        tab[i][j] = None
    yield from rec(0)
def jm_random(n, steps, rng):
    # incidence cube representation; start from cyclic square
    M = {}
    for i in range(n):
        for j in range(n):
            for k in range(n): M[(i, j, k)] = 1 if (i + j) % n == k else 0
    improper = None
    for _ in range(steps):
        if improper is None:
            while True:
                t = (rng.randrange(n), rng.randrange(n), rng.randrange(n))
                if M[t] == 0: break
            x, y, z = t
            x1 = next(a for a in range(n) if M[(a, y, z)] == 1)
            y1 = next(b for b in range(n) if M[(x, b, z)] == 1)
            z1 = next(c for c in range(n) if M[(x, y, c)] == 1)
        else:
            x, y, z = improper
            x1 = rng.choice([a for a in range(n) if M[(a, y, z)] == 1])
            y1 = rng.choice([b for b in range(n) if M[(x, b, z)] == 1])
            z1 = rng.choice([c for c in range(n) if M[(x, y, c)] == 1])
        M[(x, y, z)] += 1; M[(x, y1, z1)] += 1; M[(x1, y, z1)] += 1; M[(x1, y1, z)] += 1
        M[(x1, y, z)] -= 1; M[(x, y1, z)] -= 1; M[(x, y, z1)] -= 1; M[(x1, y1, z1)] -= 1
        improper = (x1, y1, z1) if M[(x1, y1, z1)] == -1 else None
    while improper is not None:  # finish the chain at a proper square
        x, y, z = improper
        x1 = rng.choice([a for a in range(n) if M[(a, y, z)] == 1])
        y1 = rng.choice([b for b in range(n) if M[(x, b, z)] == 1])
        z1 = rng.choice([c for c in range(n) if M[(x, y, c)] == 1])
        M[(x, y, z)] += 1; M[(x, y1, z1)] += 1; M[(x1, y, z1)] += 1; M[(x1, y1, z)] += 1
        M[(x1, y, z)] -= 1; M[(x, y1, z)] -= 1; M[(x, y, z1)] -= 1; M[(x1, y1, z1)] -= 1
        improper = (x1, y1, z1) if M[(x1, y1, z1)] == -1 else None
    tab = tuple(tuple(next(k for k in range(n) if M[(i, j, k)] == 1) for j in range(n)) for i in range(n))
    return tab
def is_latin(t, n):
    return all(sorted(r) == list(range(n)) for r in t) and all(sorted(t[i][j] for i in range(n)) == list(range(n)) for j in range(n))
if __name__ == '__main__':
    print(sum(1 for _ in latin_squares(4)))
    rng = random.Random(1)
    for _ in range(20): assert is_latin(jm_random(6, 200, rng), 6)
    print('jm ok')
