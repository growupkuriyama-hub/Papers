"""Exp 2: learners on finite PCFG samples of F (positive data), by context shape.

Learners (all compute an estimate of the subject category used by the question rule Aux X VP):
  SUBST_<shape>  : Clark-Eyraud-style substitution graph. Substrings u, v are linked if they
                   share an observed context of the given shape; class of 'the boy'.
                   (exists-one-shared-context semantics; pooling shapes = union of links)
  ATTEST_<shape> : concept learner on positive data. u is accepted iff, for every required
                   shape s, u has been observed in some context of shape s that is also an
                   observed context of every simple NP (forall-style, attested only).
  MQ_<shape>     : concept learner with membership queries. Take the observed contexts of the
                   simple NPs (all of them) restricted to the shape; accept u iff l u r is in L
                   for all those contexts (Earley oracle). Candidate pool includes held-out
                   material: the unseen noun 'dog', deeper centre embedding, and wrapper strings.
Metrics per learner: number of accepted complex NPs, accepted non-NPs by type (E: complement
wrapper, K: coordination wrapper, OTHER).  Seeds 1..3; sample sizes 100..3000 sentences.
"""
import random
import sys
from collections import defaultdict
from fgrammar import make_grammar, Earley

P = {
    'U': [(['S'], 0.8), (['S', 'and', 'U'], 0.2)],
    'S': [(['NP', 'Aux', 'VP'], 1.0)],
    'NP': [(['the', 'N'], 0.75), (['NP', 'RC'], 0.25)],
    'RC': [(['who', 'Aux', 'VP'], 0.6), (['who', 'NP', 'Aux', 'Vt'], 0.4)],
    'VP': [(['Vi'], 0.4), (['Vt', 'NP'], 0.45), (['Vc', 'that', 'S'], 0.15)],
    'N': [(['boy'], 0.5), (['girl'], 0.5)],
    'Aux': [(['can'], 1.0)], 'Vi': [(['swim'], 1.0)], 'Vt': [(['see'], 1.0)], 'Vc': [(['say'], 1.0)],
}


def sample(sym, rng, depth=0):
    if sym not in P:
        return [sym]
    if depth > 12:
        rules = [P[sym][0]]
    else:
        rules = P[sym]
    r = rng.random() * sum(p for _, p in rules)
    acc = 0
    rhs = rules[-1][0]
    for cand, p in rules:
        acc += p
        if r <= acc:
            rhs = cand
            break
    out = []
    for x in rhs:
        out += sample(x, rng, depth + 1)
    return out


GFULL = make_grammar(nouns=('boy', 'girl', 'dog'))
ORACLE = Earley(GFULL)
_mem = {}


def inL(t):
    if t not in _mem:
        _mem[t] = ORACLE.recognize(t, 'U')
    return _mem[t]


def isNP(t):
    k = ('NP',) + t
    if k not in _mem:
        _mem[k] = ORACLE.recognize(t, 'NP')
    return _mem[k]


def kind(u):
    if isNP(u):
        return 'NP'
    if 'and' in u:
        return 'K'
    if 'that' in u:
        return 'E'
    return 'OTHER'


def shape(l, r):
    if not l and not r:
        return None
    if not l:
        return 'INIT'
    if not r:
        return 'FIN'
    return 'INT'


def run(m, seed, maxsub=9):
    rng = random.Random(seed)
    sents = [tuple(sample('U', rng)) for _ in range(m)]
    sents = [s for s in sents if len(s) <= 22]
    ctx_of = defaultdict(set)      # u -> contexts
    for w in sents:
        for i in range(len(w)):
            for j in range(i + 1, min(len(w), i + maxsub) + 1):
                ctx_of[w[i:j]].add((w[:i], w[j:]))
    Y0 = [('the', 'boy'), ('the', 'girl')]
    cy = set.intersection(*(ctx_of.get(y, set()) for y in Y0))
    res = {}
    # SUBST learners
    for shp in ['INIT', 'FIN', 'INIT+FIN', 'ALL']:
        allowed = {'INIT': {'INIT'}, 'FIN': {'FIN'}, 'INIT+FIN': {'INIT', 'FIN'},
                   'ALL': {'INIT', 'FIN', 'INT'}}[shp]
        by_ctx = defaultdict(list)
        for u, cs in ctx_of.items():
            for c in cs:
                if shape(*c) in allowed:
                    by_ctx[c].append(u)
        parent = {}

        def find(a):
            while parent.get(a, a) != a:
                parent[a] = parent.get(parent[a], parent[a])
                a = parent[a]
            return a
        for c, us in by_ctx.items():
            r0 = find(us[0])
            for u in us[1:]:
                ru = find(u)
                if ru != r0:
                    parent[ru] = r0
        root = find(Y0[0])
        cls = [u for u in ctx_of if find(u) == root]
        res['SUBST_' + shp] = tally(cls)
    # ATTEST learners (forall-style on positive data)
    obs_shapes = defaultdict(set)
    for u, cs in ctx_of.items():
        for c in cs & cy:
            obs_shapes[u].add(shape(*c))
    for shp, req in [('INIT', {'INIT'}), ('FIN', {'FIN'}), ('INIT+FIN', {'INIT', 'FIN'})]:
        cls = [u for u in ctx_of if req <= obs_shapes[u]]
        res['ATTEST_' + shp] = tally(cls)
    # MQ learners on an extended candidate pool
    pool = set(u for u in ctx_of if len(u) <= 9) | HELDOUT
    for shp, req in [('INIT', {'INIT'}), ('FIN', {'FIN'}), ('INIT+FIN', {'INIT', 'FIN'})]:
        C = [c for c in cy if shape(*c) in req and len(c[0]) + len(c[1]) <= 6]
        C = sorted(C, key=lambda c: len(c[0]) + len(c[1]))[:6]
        cls = [u for u in pool if C and all(inL(c[0] + u + c[1]) for c in C)]
        t = tally(cls)
        t['heldout_NP_ok'] = sum(1 for u in cls if u in HELDOUT and isNP(u))
        t['heldout_NP_total'] = sum(1 for u in HELDOUT if isNP(u))
        res['MQ_' + shp] = t
    return res


HELDOUT = {
    tuple('the dog'.split()), tuple('the dog who can swim'.split()),
    tuple('the dog who the girl who the boy can see can see'.split()),
    tuple('the dog who can say that the girl can swim'.split()),
    tuple('the boy can say that the dog'.split()),          # E wrapper
    tuple('the dog and the girl can swim'.split()),         # K wrapper
    tuple('the dog who'.split()),                           # linear-analysis piece
}


def tally(cls):
    t = defaultdict(int)
    for u in cls:
        k = kind(u)
        if k == 'NP':
            t['NP_complex' if len(u) > 2 else 'NP_simple'] += 1
        else:
            t[k] += 1
    return dict(t)


def main():
    rows = []
    for m in [100, 300, 1000, 3000]:
        agg = defaultdict(lambda: defaultdict(int))
        for seed in [1, 2, 3]:
            r = run(m, seed)
            for k, v in r.items():
                for kk, vv in v.items():
                    agg[k][kk] += vv
        print(f"\n=== m = {m} sentences (sums over 3 seeds) ===")
        for k in sorted(agg):
            d = agg[k]
            print(f"  {k:15s} simpleNP={d.get('NP_simple', 0):3d} complexNP={d.get('NP_complex', 0):5d} "
                  f"E={d.get('E', 0):4d} K={d.get('K', 0):4d} OTHER={d.get('OTHER', 0):4d}"
                  + (f"  heldoutNP {d['heldout_NP_ok']}/{d['heldout_NP_total']}" if 'heldout_NP_total' in d else ''))
    return 0


if __name__ == '__main__':
    sys.exit(main())
