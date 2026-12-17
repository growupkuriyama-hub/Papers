"""Check of the chain case in the proof of thm:cftg-poly (paper 11), seeded.

Carrier A = Z3, binary op f(x,y) = x + 2y + 1 (mod 3): every basic translation is bijective.
A pattern is a path: root -> ... -> Z_1(slot) -> ... -> Z_L(slot) -> leaf, where every path node is
either f with the path in one argument and an off-path subtree in the other (the off-path subtree may
contain the root parameter x, so the rows xi in A genuinely differ), or a switched unary hole Z_t.
Hole values are random permutations of A (base p_t, alternative p'_t).
We compute, per row, the composite permutations, find a block by prefix products in Sym(A)^A
(exactly as in the proof), and verify by DIRECT evaluation of the pattern that switching the block
leaves the root value unchanged in every row."""
import itertools, random
q = 3
f = lambda x, y: (x + 2 * y + 1) % q
PERMS = list(itertools.permutations(range(q)))

def rand_offpath(rnd, depth, allow_x):
    if depth == 0 or rnd.random() < 0.4:
        return ('x',) if (allow_x and rnd.random() < 0.5) else ('c', rnd.randrange(q))
    return ('f', rand_offpath(rnd, depth - 1, allow_x), rand_offpath(rnd, depth - 1, allow_x))

def ev(t, xi):
    if t[0] == 'x': return xi
    if t[0] == 'c': return t[1]
    return f(ev(t[1], xi), ev(t[2], xi))

def build(rnd, L):
    # path as list of steps from root downwards: ('hole', t) or ('f', side, offpath)
    path = []
    for t in range(L):
        for _ in range(rnd.randrange(3)):
            path.append(('f', rnd.randrange(2), rand_offpath(rnd, 2, True)))
        path.append(('hole', t))
    bottom = rand_offpath(rnd, 2, True)
    return path, bottom

def evaluate(path, bottom, vals, xi):
    v = ev(bottom, xi)
    for step in reversed(path):
        if step[0] == 'hole': v = vals[step[1]][v]
        else:
            o = ev(step[2], xi); v = f(v, o) if step[1] == 0 else f(o, v)
    return v

def compose(a, b): return tuple(a[b[i]] for i in range(q))       # a after b
def inv(a):
    r = [0] * q
    for i, ai in enumerate(a): r[ai] = i
    return tuple(r)

def find_block(path, base, alt):
    # per row xi: Phi = chi_0 F_1 chi_1 ... ; prefix products of eps_t in Sym(A)^rows
    rows = range(q); L = len(base)
    seg = {xi: [] for xi in rows}  # fixed maps between holes, top-down
    for xi in rows:
        cur = tuple(range(q)); segs = []
        for step in path:
            if step[0] == 'hole': segs.append(cur); cur = tuple(range(q))
            else:
                o = ev(step[2], xi)
                m = tuple(f(v, o) if step[1] == 0 else f(o, v) for v in range(q))
                cur = compose(cur, m)
        segs.append(cur); seg[xi] = segs
    def prefix(t_end):
        # E_t = prod_{t'<=t} eps_t', with P_t = chi_0 F_1 ... chi_{t-1} F_t at base, eps = P delta P^-1
        out = {}
        for xi in rows:
            P = tuple(range(q)); E = tuple(range(q))
            for t in range(t_end):
                P = compose(P, seg[xi][t]); P = compose(P, base[t])
                delta = compose(inv(base[t]), alt[t])
                E = compose(E, compose(P, compose(delta, inv(P))))
            out[xi] = E
        return tuple(out[xi] for xi in rows)
    seen = {}
    for t in range(L + 1):
        key = prefix(t)
        if key in seen: return list(range(seen[key], t))
        seen[key] = t
    return None

if __name__ == '__main__':
    rnd = random.Random(2026); bound = len(PERMS) ** q
    checked = 0
    for trial in range(60):
        L = rnd.randrange(5, 40)
        path, bottom = build(rnd, L)
        base = [rnd.choice(PERMS) for _ in range(L)]; alt = [rnd.choice(PERMS) for _ in range(L)]
        blk = find_block(path, base, alt)
        if blk is None:
            assert L < bound; continue
        sw = [alt[t] if t in blk else base[t] for t in range(L)]
        for xi in range(q):
            assert evaluate(path, bottom, sw, xi) == evaluate(path, bottom, base, xi), (trial, xi, blk)
        checked += 1
    print(f'blocks found and verified by direct evaluation in {checked}/60 random patterns (group bound {bound})')
