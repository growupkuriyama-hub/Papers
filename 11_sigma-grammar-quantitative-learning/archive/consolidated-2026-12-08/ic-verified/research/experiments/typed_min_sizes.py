"""Finite checks for paper 11 (seeded, deterministic).

Generic engine: a grammar is a list of rules (lhs, op, children); `op` maps the
tuple of children TYPES to the result TYPE and carries a cost c >= 0.  Minimal
object size per (nonterminal, type) is computed by the fixpoint
  best[X,p] = min over rules X <- op(Y1..Yk) and types p_j with op(p_1..p_k)=p
              of c + sum best[Yj,pj]
(Bellman-Ford; valid because sizes are additive and costs nonnegative).
Checks:
 E1  monadic CFTG, affine observer over Z2 with a constant op: tau(X_n,id) = 2^n, theta = 1.
 E2  2-MCFG with empty components, trivial typing (fresh completion {1,z}): tau = 2^n, theta = 2.
 E3  random monadic CFTGs over Z3 with automorphic ops (x->x+c, x->-x+c, f(x,y)=x+y):
     tau/theta stays small (no blow-up), versus the same grammars with x->0 allowed.
"""
import itertools, random, sys

def fixpoint(rules, types_of):
    INF = float('inf'); best = {}
    changed = True
    while changed:
        changed = False
        for (X, cost, op, kids) in rules:
            doms = [[(p, best[(Y, p)]) for p in types_of(Y) if (Y, p) in best] for Y in kids]
            for combo in itertools.product(*doms):
                p = op(*[q for q, _ in combo]); s = cost + sum(v for _, v in combo)
                if s < best.get((X, p), INF):
                    best[(X, p)] = s; changed = True
    return best

def thick(best, nts):
    th = max(min(v for (Y, p), v in best.items() if Y == X) for X in nts)
    tau = max(best.values()); return th, tau

# ---------- E1: monadic CFTG over Z2: u(x)=x, z(x)=0 ; sort-1 types are maps as tuples (m(0), m(1))
ID, C0 = (0, 1), (0, 0)
comp = lambda f, g: (f[g[0]], f[g[1]])
def e1(n):
    rules = [('X0', 1, lambda: ID, [])]              # X0(x) -> u(x)
    for i in range(1, n + 1):
        rules.append((f'X{i}', 0, comp, [f'X{i-1}', f'X{i-1}']))  # X_i(x) -> X_{i-1}(X_{i-1}(x))
        rules.append((f'X{i}', 1, lambda: C0, []))                 # X_i(x) -> z(x)
    best = fixpoint(rules, lambda Y: [ID, C0])
    return thick(best, [f'X{i}' for i in range(n + 1)]), best[(f'X{n}', ID)]

# ---------- E2: 2-MCFG, fresh-completion trivial typing: per component 1 (empty) or z (nonempty)
def cat(a, b): return 'z' if 'z' in (a, b) else '1'
def e2(n):
    rules = [('X0', 1, lambda: ('z', '1'), [])]      # X0 -> (a, eps)
    for i in range(1, n + 1):
        rules.append((f'X{i}', 0, lambda p, q: (cat(p[0], q[0]), cat(p[1], q[1])), [f'X{i-1}', f'X{i-1}']))
        rules.append((f'X{i}', 2, lambda: ('z', 'z'), []))         # X_i -> (c, d)
    T = [(a, b) for a in 'z1' for b in 'z1']
    best = fixpoint(rules, lambda Y: T)
    return thick(best, [f'X{i}' for i in range(n + 1)]), best[(f'X{n}', ('z', '1'))]

# ---------- E3: random monadic CFTGs over Z3
q = 3
def mk_maps(allow_const):
    ms = [tuple((s * x + c) % q for x in range(q)) for s in (1, q - 1) for c in range(q)]
    if allow_const: ms += [tuple([c] * q) for c in range(q)]
    return ms
def e3(seed, allow_const, n0=3, n1=3, nrules=12):
    rnd = random.Random(seed); maps = mk_maps(allow_const)
    N0 = [f'A{i}' for i in range(n0)]; N1 = [f'F{i}' for i in range(n1)]
    rules = []
    for X in N0: rules.append((X, 1, (lambda c: (lambda: c))(rnd.randrange(q)), []))
    for X in N1: rules.append((X, 1, (lambda m: (lambda: m))(rnd.choice(maps)), []))
    for _ in range(nrules):
        kind = rnd.randrange(4)
        if kind == 0:   # A -> f(B, B')   f = +
            rules.append((rnd.choice(N0), 1, lambda a, b: (a + b) % q, [rnd.choice(N0), rnd.choice(N0)]))
        elif kind == 1: # A -> F(B)      application
            rules.append((rnd.choice(N0), 0, lambda m, a: m[a], [rnd.choice(N1), rnd.choice(N0)]))
        elif kind == 2: # F(x) -> F'(F''(x))  composition
            rules.append((rnd.choice(N1), 0, comp, [rnd.choice(N1), rnd.choice(N1)]))
        else:           # F(x) -> g(F'(x)) with g a random unary map of the observer (cost 1)
            m = rnd.choice(maps)
            rules.append((rnd.choice(N1), 1, (lambda m: (lambda f: comp(m, f)))(m), [rnd.choice(N1)]))
    types = lambda Y: list(range(q)) if Y.startswith('A') else [tuple(t) for t in itertools.product(range(q), repeat=q)]
    best = fixpoint(rules, types)
    nts = sorted({Y for (Y, _) in best})
    return thick(best, nts)

if __name__ == '__main__':
    print('E1 monadic CFTG, affine Z2 with constant op')
    for n in range(1, 9):
        (th, tau), t = e1(n); print(f'  n={n} theta={th} tau={tau} tau(X_n,id)={t}'); assert t == 2 ** n and th == 1
    print('E2 2-MCFG with empty components, trivial typing')
    for n in range(1, 9):
        (th, tau), t = e2(n); print(f'  n={n} theta={th} tau={tau} tau(X_n,(z,1))={t}'); assert t == 2 ** n and th == 2
    print('E3 random monadic CFTGs over Z3 (seeds 0..199)')
    for allow in (False, True):
        worst = 0
        for seed in range(200):
            th, tau = e3(seed, allow); worst = max(worst, tau / th)
        print(f'  constants allowed={allow}: max tau/theta = {worst:.2f}')
