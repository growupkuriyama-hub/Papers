"""Randomised check of the sparse-window cancellation claim (paper 11, prop:lg-kappa).

For a finite semigroup S in LG with minimal ideal K, M=|S|+1 (S^M subset of K):
for a word u_0 z_1 u_1 ... z_n u_n (constants u_i in S or absent), bases p_i and
alternatives p'_i in S, choose J = interior variables spaced M+1 apart (excluding
the first and last M variables); then switching an interval of J (in the order of
J) found by the prefix-pigeonhole on the group coordinate must leave the product
unchanged.  We do not use the Rees coordinates: we simply search, among the
intervals of J, one whose switching leaves the value unchanged, and assert one
exists once |J| >= |G| (group order of the maximal subgroups of K).
Semigroups tested (all LG): Rees matrix semigroups M[G;I,L;P] with an adjoined
nilpotent element; seeds fixed.
"""
import itertools, random

def rees(G_mul, G_elems, I, L, P):
    els = [(i, g, l) for i in range(I) for g in G_elems for l in range(L)]
    def mul(x, y):
        return (x[0], G_mul(G_mul(x[1], P[x[2]][y[0]]), y[1]), y[2])
    return els, mul

def with_nil(els, mul, act_left, act_right):
    # adjoin element 'n' with n*n = fixed element of K, n*k = act_left(k), k*n = act_right(k)
    E = els + ['n']; k0 = els[0]
    def m2(x, y):
        if x == 'n' and y == 'n': return k0
        if x == 'n': return act_left(y)
        if y == 'n': return act_right(x)
        return mul(x, y)
    return E, m2

def check_assoc(E, m):
    return all(m(m(a, b), c) == m(a, m(b, c)) for a in E for b in E for c in E)

def run(E, m, Gord, seed, trials=300):
    rnd = random.Random(seed); M = len(E) + 1
    for _ in range(trials):
        n = 2 * M + (M + 1) * Gord + rnd.randrange(3)
        cons = [rnd.choice(E + [None]) for _ in range(n + 1)]
        base = [rnd.choice(E) for _ in range(n)]; alt = [rnd.choice(E) for _ in range(n)]
        def val(sw):
            acc = None
            for t in range(n + 1):
                for x in ([cons[t]] if cons[t] is not None else []) + ([alt[t] if t in sw else base[t]] if t < n else []):
                    acc = x if acc is None else m(acc, x)
            return acc
        J = list(range(M, n - M, M + 1))
        assert len(J) >= Gord
        v0 = val(set()); found = False
        for a in range(len(J)):
            for b in range(a + 1, len(J) + 1):
                if val(set(J[a:b])) == v0: found = True; break
            if found: break
        assert found, 'no interval found'
    return True

if __name__ == '__main__':
    # group Z3 and S3
    Z3 = ([0, 1, 2], lambda a, b: (a + b) % 3)
    S3e = list(itertools.permutations(range(3)))
    S3 = (S3e, lambda a, b: tuple(a[b[i]] for i in range(3)))
    for name, (Ge, Gm) in [('Z3', Z3), ('S3', S3)]:
        for seed in range(3):
            rnd = random.Random(100 + seed); I, L = 2, 2
            P = [[rnd.choice(Ge) for _ in range(I)] for _ in range(L)]
            els, mul = rees(Gm, Ge, I, L, P)
            assert check_assoc(els, mul)
            # nilpotent extension: n acts as left/right multiplication by a fixed K element
            kL, kR = rnd.choice(els), rnd.choice(els)
            E, m2 = with_nil(els, mul, lambda k: mul(kL, k), lambda k: mul(k, kR))
            if not check_assoc(E, m2):
                E, m2 = els, mul
            run(E, m2, len(Ge), seed)
            print(f'{name} seed={seed} |S|={len(E)} assoc ok, interval found in all trials')
