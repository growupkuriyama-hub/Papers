"""E1/E2: exact representative sizes; tests of Theorem A (linear group observers),
the AND/XOR separation, the 2-element dichotomy gadgets, and S3 commutator growth.
Run: python3 -I exp_representatives.py  (from tools/), seed fixed below."""
import random, sys, json, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from treelib import *

random.seed(20261205)
OUT = {}

# ---------------------------------------------------------------- E1 sanity: solver vs brute force
def productive_trim(rules):
    du, _ = untyped_min_sizes(rules)
    return [r for r in rules if r[0] in du and all(c in du for c in r[2])]

def brute_typed(rules, alg, maxsize):
    nts = {A for A, _, _ in rules}
    best = {}
    for A in nts:
        for t in enumerate_lang(rules, A, maxsize):
            k = (A, ev(alg, t))
            s = size(t)
            if k not in best or s < best[k]:
                best[k] = s
    return best

SIG = {'a': 0, 'b': 0, 'g': 1, 'f': 2}

def rand_rtg(m, sig=SIG, maxrules=3):
    rules = []
    syms = list(sig)
    for A in range(m):
        for _ in range(random.randint(1, maxrules)):
            f = random.choice(syms)
            rules.append((A, f, [random.randrange(m) for _ in range(sig[f])]))
    rules = productive_trim(rules)
    return rules

checks = 0
mism = 0
for trial in range(300):
    q = random.choice([2, 3])
    alg = {}
    for f, k in SIG.items():
        table = {args: random.randrange(q) for args in itertools.product(range(q), repeat=k)}
        alg[f] = (lambda tb: (lambda *a: tb[a]))(table)
    rules = rand_rtg(random.randint(1, 3))
    if not rules:
        continue
    d, rep = typed_min_sizes(rules, alg)
    b = brute_typed(rules, alg, 9)
    for k, s in b.items():
        checks += 1
        if d.get(k) != s:
            mism += 1
    for k, s in d.items():
        if s <= 9 and b.get(k) != s:
            mism += 1
        assert size(rep[k]) == s and ev(alg, rep[k]) == k[1]
OUT['E1_solver_vs_bruteforce'] = {'pairs_checked': checks, 'mismatches': mism}
print('E1 solver vs brute force:', checks, 'pairs, mismatches =', mism)

# ---------------------------------------------------------------- E2a AND/XOR original family
def G_and_xor(n):
    R = [(0, 'a', []), (0, 'b', [])]
    for i in range(1, n + 1):
        R += [(i, 'a', []), (i, 'f', [i - 1, i - 1])]
    return R
AND = {'a': lambda: 0, 'b': lambda: 1, 'f': lambda p, q: p & q}
XOR = {'a': lambda: 0, 'b': lambda: 1, 'f': lambda p, q: p ^ q}
rows = []
for n in range(0, 13):
    R = G_and_xor(n)
    th, ta, _ = theta_tau(R, AND)
    th2, tx, _ = theta_tau(R, XOR)
    assert th == 1 and ta == 2 ** (n + 1) - 1 and tx == 2 * n + 1, (n, ta, tx)
    rows.append((n, th, ta, tx))
OUT['E2a_and_xor'] = rows
print('E2a AND/XOR closed forms verified for n=0..12')

# ---------------------------------------------------------------- groups and linear-word operations
def zmod_alg(mods):
    """abelian group Z_m1 x ... as tuples; endomorphisms sampled as random
    integer matrices compatible with the orders (checked)."""
    elems = list(itertools.product(*[range(m) for m in mods]))
    add = lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, mods))
    return elems, add

def all_endos(elems, mul):
    """brute-force all endomorphisms of a small group (elems list)."""
    e = [x for x in elems if all(mul(x, y) == y for y in elems)][0]
    # generators: greedy
    gens, span = [], {e}
    def closure(gs):
        S = {e}
        frontier = [e]
        while frontier:
            x = frontier.pop()
            for g in gs:
                y = mul(x, g)
                if y not in S:
                    S.add(y); frontier.append(y)
        return S
    for x in elems:
        if x not in span:
            gens.append(x); span = closure(gens)
    # words for each element in terms of gens
    word = {e: []}
    frontier = [e]
    while frontier:
        x = frontier.pop(0)
        for i, g in enumerate(gens):
            y = mul(x, g)
            if y not in word:
                word[y] = word[x] + [i]; frontier.append(y)
    endos = []
    for imgs in itertools.product(elems, repeat=len(gens)):
        phi = {}
        for x in elems:
            v = e
            for i in word[x]:
                v = mul(v, imgs[i])
            phi[x] = v
        if all(phi[mul(x, y)] == mul(phi[x], phi[y]) for x in elems for y in elems):
            endos.append(phi)
    return endos, e

def inverse_map(elems, mul, e):
    return {x: [y for y in elems if mul(x, y) == e][0] for x in elems}

def linear_word_op(k, elems, mul, maps):
    perm = list(range(k)); random.shuffle(perm)
    consts = [random.choice(elems) for _ in range(k + 1)]
    psis = [random.choice(maps) for _ in range(k)]
    def op(*ps):
        v = consts[0]
        for j in range(k):
            v = mul(v, psis[j][ps[perm[j]]])
            v = mul(v, consts[j + 1])
        return v
    return op

def davenport_bruteforce(elems, add, zero):
    # smallest D with every sequence of length D having nonempty zero-sum subseq
    # (multiset search, small groups only)
    nz = [x for x in elems]
    best = 0
    for L in range(1, len(elems) + 1):
        found_free = False
        for seq in itertools.combinations_with_replacement(nz, L):
            ok = True
            for r in range(1, L + 1):
                for sub in itertools.combinations(seq, r):
                    s = zero
                    for x in sub:
                        s = add(s, x)
                    if s == zero:
                        ok = False; break
                if not ok:
                    break
            if ok:
                found_free = True; break
        if found_free:
            best = L
        else:
            break
    return best + 1

def s3():
    elems = list(itertools.permutations(range(3)))
    mul = lambda x, y: tuple(x[y[i]] for i in range(3))
    return elems, mul

groups = []
for mods in [(2,), (3,), (4,), (2, 2), (5,), (2, 3)]:
    el, add = zmod_alg(mods)
    endos, e = all_endos(el, add)
    D = davenport_bruteforce(el, add, e)
    groups.append(('Z' + 'x'.join(map(str, mods)), el, add, endos, True, D))
el, mul = s3()
endos, e = all_endos(el, mul)
inv = inverse_map(el, mul, e)
antis = [{x: inv[phi[x]] for x in el} for phi in endos]
groups.append(('S3', el, mul, endos + antis, False, len(el)))

viol = []
stats = []
SIG3 = {'a': 0, 'b': 0, 'g': 1, 'f': 2, 'k': 3}
for name, el, mul, maps, abel, kappa in groups:
    worst = 0.0
    tested = 0
    for trial in range(250):
        alg = {f: linear_word_op(k, el, mul, maps) for f, k in SIG3.items()}
        m = random.randint(1, 5)
        rules = rand_rtg(m, SIG3, 3)
        if not rules:
            continue
        th, ta, mu = theta_tau(rules, alg)
        r = max(len(c) for _, _, c in rules)
        bound = th + (kappa - 1) * mu * (1 + max(r - 1, 0) * th)
        tested += 1
        worst = max(worst, ta / bound)
        if ta > bound:
            viol.append((name, rules, th, ta, mu, bound))
    stats.append({'group': name, 'kappa': kappa, 'instances': tested, 'max_tau_over_bound': round(worst, 4)})
OUT['E2b_linear_word_bound'] = {'stats': stats, 'violations': len(viol)}
print('E2b Theorem A bound tests:', stats, 'violations =', len(viol))

# ---------------------------------------------------------------- E2c 2-element dichotomy: all 16 binary ops
def bin_op(tt):  # tt = (f00,f01,f10,f11)
    return lambda p, q: tt[2 * p + q]

def is_affine(tt):
    return tt[0] ^ tt[1] ^ tt[2] ^ tt[3] == 0

def gadget_family(tt, n):
    """RTG of Theorem D (proof construction): A_i -> zero-const | AND-gadget(A_{i-1},A_{i-1}).
    Ground constants: a (0), b (1).  Builds the AND gadget from
    f = ((p^al)&(q^be))^ga using negation gadgets f(.,c) / f(c,.)."""
    # recover alpha,beta,gamma
    for al, be, ga in itertools.product((0, 1), repeat=3):
        if all(tt[2 * p + q] == (((p ^ al) & (q ^ be)) ^ ga) for p in (0, 1) for q in (0, 1)):
            break
    else:
        raise ValueError
    rules = [('Z', 'a', []), ('O', 'b', [])]
    const = {0: 'Z', 1: 'O'}
    cnt = [0]
    def fresh():
        cnt[0] += 1
        return 'N%d' % cnt[0]
    # negation gadget on X: returns nonterminal computing not(X)
    def neg(X):
        Y = fresh()
        if al != ga:      # f(p, c) with c = not beta gives p ^ al ^ ga
            rules.append((Y, 'f', [X, const[1 - be]]))
        elif be != ga:    # f(c, p) with c = not alpha gives p ^ be ^ ga
            rules.append((Y, 'f', [const[1 - al], X]))
        else:
            raise ValueError('AND/OR type: no negation needed')
        return Y
    rules += [(('A', 0), 'a', []), (('A', 0), 'b', [])]
    if al == be == ga:
        # AND-type (0,0,0) or OR-type (1,1,1): rare value is (not ga) and
        # forces both children to the same rare value; short constant has value ga.
        short = 'a' if ga == 0 else 'b'
        for i in range(1, n + 1):
            rules += [(('A', i), short, []), (('A', i), 'f', [('A', i - 1), ('A', i - 1)])]
        return rules
    for i in range(1, n + 1):
        X = ('A', i - 1)
        # f is rare (= not ga) iff x == not al and y == not be; we want x==y==1
        x = neg(X) if (1 ^ (1 - al)) else X
        y = neg(X) if (1 ^ (1 - be)) else X
        Wn = fresh()
        rules.append((Wn, 'f', [x, y]))   # rare output (= not ga) iff x,y are 1
        top = neg(Wn) if (1 ^ (1 - ga)) else Wn
        A = ('A', i)
        rules.append((A, 'a', []))
        # A -> copy of top's rule (avoid unit rules)
        for (L, f, ch) in list(rules):
            if L == top:
                rules.append((A, f, list(ch)))
                break
    return rules

dich = []
for tt in itertools.product((0, 1), repeat=4):
    alg = {'a': lambda: 0, 'b': lambda: 1, 'f': bin_op(tt)}
    if is_affine(tt):
        # Theorem A applies; check growth of tau on the original family as illustration
        seq = [theta_tau(G_and_xor(n), alg)[1] for n in range(1, 11)]
        dich.append({'op': tt, 'affine': True, 'tau_on_G_n(n=1..10)': seq})
    else:
        seq = []
        for n in range(1, 11):
            R = gadget_family(tt, n)
            th, ta, mu = theta_tau(R, alg)
            nts = len({A for A, _, _ in R})
            seq.append((n, len(R), nts, th, ta))
            assert ta >= 2 ** n, (tt, n, ta)
        dich.append({'op': tt, 'affine': False, 'gadget_family(n,rules,nts,theta,tau)': seq})
OUT['E2c_two_element'] = dich
print('E2c: every non-affine binary op: gadget family tau >= 2^n verified n=1..10')
for d_ in dich:
    if not d_['affine']:
        print('  ', d_['op'], d_['gadget_family(n,rules,nts,theta,tau)'][-1])

# ---------------------------------------------------------------- E2d S3 non-linear (commutator) exploration
el, mul = s3()
inv = inverse_map(el, mul, e)
comm = lambda p, q: mul(mul(inv[p], inv[q]), mul(p, q))
t01 = (1, 0, 2); t12 = (0, 2, 1); r = (1, 2, 0)
alg = {'a': lambda: t01, 'b': lambda: t12, 'c': lambda: r, 'f': comm}
res = []
for n in range(1, 12):
    R = [(0, 'a', []), (0, 'b', []), (0, 'c', [])]
    for i in range(1, n + 1):
        R += [(i, 'a', []), (i, 'f', [i - 1, i - 1])]
    th, ta, mu = theta_tau(R, alg)
    res.append((n, th, ta))
OUT['E2d_S3_commutator_family'] = res
print('E2d S3 commutator family (n,theta,tau):', res)

os.makedirs(os.path.join(os.path.dirname(__file__), '..', 'results'), exist_ok=True)
with open(os.path.join(os.path.dirname(__file__), '..', 'results', 'exp_representatives.json'), 'w') as fh:
    json.dump(OUT, fh, indent=1, default=str)
