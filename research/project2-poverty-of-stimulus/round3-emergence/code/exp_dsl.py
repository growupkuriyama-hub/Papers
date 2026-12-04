"""Exhaustive MDL over locate-rule programs (DSL_dom vs DSL_seq) in the world F+.
Conditions and metrics are fixed in 08_EXPERIMENTS.md section 0 (committed before running).

Trees: ('S', [children]) with leaves ('Aux', 'can') etc.  A sentence is generated with its tree
(the learner's own G1-type parse; the main-clause position is never given as a label).
Training items:
  ('Q', tree, idx)   : a question; idx = the token index of the fronted auxiliary in the
                       declarative source (recoverable from the question string because deleting
                       different 'can'/'will' occurrences gives different strings in F+).
  ('TAG', tree, aux) : a tag question; only the auxiliary TYPE of the tag is observed.
A program is consistent with an item iff (Q) it selects idx, (TAG) it selects an Aux of that type.
"""
import itertools
import sys
from collections import defaultdict

N_TRAIN = ['boy', 'girl']
AUXES = ['can', 'will']


# ---------------- generation ----------------
def NPs(depth, nouns):
    for n in nouns:
        yield ('NP', [('the', 'the'), ('N', n)])
    if depth > 0:
        for base in NPs(depth - 1, nouns):
            for rc in RCs(depth - 1, nouns):
                yield ('NP', [base, rc])


def RCs(depth, nouns):
    for a in AUXES:
        for vp in VPs(depth, nouns, allow_c=False):
            yield ('RC', [('who', 'who'), ('Aux', a), vp])
        for np_ in NPs(depth, nouns):
            yield ('RC', [('who', 'who'), np_, ('Aux', a), ('Vt', 'see')])


def VPs(depth, nouns, allow_c=True):
    yield ('VP', [('Vi', 'swim')])
    for np_ in NPs(depth, nouns):
        yield ('VP', [('Vt', 'see'), np_])
    if allow_c and depth > 0:
        for s0 in S0s(depth - 1, nouns):
            yield ('VP', [('Vc', 'say'), ('that', 'that'), s0])


def S0s(depth, nouns):
    for np_ in NPs(depth, nouns):
        for a in AUXES:
            for vp in VPs(depth, nouns, allow_c=False):
                yield ('S', [np_, ('Aux', a), vp])


def leaves(t):
    if isinstance(t[1], str):
        return [t]
    out = []
    for c in t[1]:
        out += leaves(c)
    return out


def make_S(subj, aux, vp, adv=None):
    kids = []
    if adv is not None:
        kids += [('Adv', adv[1] + [(',', ',')])]   # the comma belongs to the adverbial constituent
    kids += [subj, ('Aux', aux), vp]
    return ('S', kids)


def is_complex(np_):
    return any(l[0] == 'Aux' for l in leaves(np_))


# ---------------- program semantics ----------------
def aux_positions(toks):
    return [i for i, t in enumerate(toks) if t[0] == 'Aux']


def run(prog, tree):
    """returns selected token index or None"""
    toks = leaves(tree)
    kids = tree[1]
    # map each root child to its token span
    spans, k = [], 0
    for c in kids:
        n = len(leaves(c))
        spans.append((k, k + n))
        k += n

    def ev(p, start_child):
        op = p[0]
        lo = spans[start_child][0] if start_child < len(kids) else len(toks)
        rng = range(lo, len(toks))
        if op == 'FIRST':
            xs = [i for i in rng if toks[i][0] == 'Aux']
            return (xs[0] if xs else None), p[1:]
        if op == 'LAST':
            xs = [i for i in rng if toks[i][0] == 'Aux']
            return (xs[-1] if xs else None), p[1:]
        if op == 'AFTER':
            c = p[1]
            nxt = start_child + 1 if start_child < len(kids) and kids[start_child][0] == c else start_child
            return ev(p[2:], nxt)
        if op == 'DAUGHTER':
            l = p[1]
            for j in range(start_child, len(kids)):
                if kids[j][0] == l:
                    s0, s1 = spans[j]
                    return (s0 if l == 'Aux' else None), p[2:]
            return None, p[2:]
        if op == 'IF':
            subj = next((kk for kk in kids if kk[0] == 'NP'), None)
            r1, rest = ev(p[2:], start_child)
            # parse r2 by skipping r1's tokens
            _, rest_after_r1 = ev_skip(p[2:])
            r2, rest2 = ev(rest_after_r1, start_child)
            return (r1 if subj is not None and is_complex(subj) else r2), rest2
        raise ValueError(p)
    val, rest = ev(list(prog), 0)
    return val if not rest else None


def ev_skip(p):
    """skip one well-formed sub-program, return (None, rest)"""
    op = p[0]
    if op in ('FIRST', 'LAST'):
        return None, p[1:]
    if op == 'AFTER':
        return ev_skip(p[2:])
    if op == 'DAUGHTER':
        return None, p[2:]
    if op == 'IF':
        _, r = ev_skip(p[2:])
        return ev_skip(r)
    raise ValueError(p)


def programs(maxlen, dsl):
    cats = ['Adv', 'NP', 'RC']
    labs = ['Aux', 'NP', 'VP', 'Adv']

    def gen(budget):
        if budget >= 1:
            yield ('FIRST',)
            yield ('LAST',)
        if dsl == 'dom' and budget >= 2:
            for l in labs:
                yield ('DAUGHTER', l)
        if budget >= 3:
            for c in cats:
                for r in gen(budget - 2):
                    yield ('AFTER', c) + r
        if budget >= 4:
            for r1 in gen(budget - 3):
                for r2 in gen(budget - 2 - len(r1)):
                    yield ('IF', 'CX') + r1 + r2
    seen = set()
    for p in gen(maxlen):
        if p not in seen:
            seen.add(p)
            yield p


# ---------------- data ----------------
def build_pools():
    simple = list(NPs(0, N_TRAIN))
    cx1 = [np_ for np_ in NPs(1, N_TRAIN) if is_complex(np_)]
    vps = list(VPs(1, N_TRAIN))
    vps_simple = [vp for vp in vps if not any(l[0] == 'Aux' for l in leaves(vp))]
    vps_comp = [vp for vp in vps if vp[1][0][0] == 'Vc']
    advs = [('Adv', [('if', 'if'), s0]) for s0 in S0s(0, N_TRAIN)]
    P = {}
    P['Q_simple'] = [make_S(s, a, vp) for s in simple for a in AUXES for vp in vps_simple]
    P['Q_adv'] = [make_S(s, a, vp, adv) for s in simple for a in AUXES for vp in vps_simple[:2] for adv in advs[:4]]
    P['Q_comp'] = [make_S(s, a, vp) for s in simple for a in AUXES for vp in vps_comp[:6]]
    P['TAG_simple'] = P['Q_simple'][:]
    P['DECL_cx'] = [make_S(s, a, vp) for s in cx1[:6] for a in AUXES for vp in vps_simple[:2]]
    P['TAG_cx'] = [make_S(s, a, vp) for s in cx1[:12] for a in AUXES[:1] for vp in vps_simple[:1]
                   if any(l[1] != a for l in leaves(s) if l[0] == 'Aux')]
    P['Q_cx_one'] = [make_S(cx1[0], 'will', vps_simple[0])]
    # diagnostic test set: complex subjects incl. depth 2, centre embedding, unseen noun, adverbials
    test_nps = [np_ for np_ in NPs(2, N_TRAIN + ['dog']) if is_complex(np_)]
    test = []
    for i, np_ in enumerate(test_nps[::7][:60]):
        for a in AUXES:
            test.append(make_S(np_, a, vps_comp[i % len(vps_comp)] if i % 3 == 0 else vps_simple[i % len(vps_simple)]))
            if i % 4 == 0:
                test.append(make_S(np_, a, vps_simple[0], advs[i % len(advs)]))
    P['TEST'] = test
    return P


def main_index(tree):
    toks = leaves(tree)
    k = 0
    for c in tree[1]:
        if c[0] == 'Aux':
            return k
        k += len(leaves(c))


def items(pool, kind):
    out = []
    for t in pool:
        if kind == 'Q':
            out.append(('Q', t, main_index(t)))
        else:
            out.append(('TAG', t, leaves(t)[main_index(t)][1]))
    return out


def consistent(prog, data):
    for kind, t, v in data:
        r = run(prog, t)
        if r is None:
            return False
        if kind == 'Q' and r != v:
            return False
        if kind == 'TAG' and leaves(t)[r][1] != v:
            return False
    return True


def classify(prog, test):
    H = L = O = 0
    for t in test:
        r = run(prog, t)
        m = main_index(t)
        subj = next(c for c in t[1] if c[0] == 'NP')
        sl = len(leaves(t[1][0])) + 1 if t[1][0][0] == 'Adv' else 0
        subj_span = range(sl, sl + len(leaves(subj)))
        if r == m:
            H += 1
        elif r is not None and r in subj_span:
            L += 1
        else:
            O += 1
    return H, L, O


def main():
    P = build_pools()
    Q = lambda name: items(P[name], 'Q')
    T = lambda name: items(P[name], 'TAG')
    conds = {
        'C1 target only': (Q('Q_simple'), []),
        'C2a +fronted adverbial Q': (Q('Q_simple') + Q('Q_adv'), []),
        'C2b +complement Q': (Q('Q_simple') + Q('Q_comp'), []),
        'C2a+b': (Q('Q_simple') + Q('Q_adv') + Q('Q_comp'), []),
        'C2c +tags (simple)': (Q('Q_simple') + T('TAG_simple'), []),
        'C2d +complex DECL (no locate info)': (Q('Q_simple'), []),
        'C3 all aux (shared locate)': (Q('Q_simple') + Q('Q_adv') + Q('Q_comp') + T('TAG_simple') + T('TAG_cx'), []),
        'C4 sharing broken (tags separate)': (Q('Q_simple') + Q('Q_adv') + Q('Q_comp'), []),
        'C5 unrelated extra simple Q': (Q('Q_simple') * 2, []),
        'C7 +1 diagnostic Q': (Q('Q_simple') + Q('Q_adv') + Q('Q_comp') + Q('Q_cx_one'), []),
    }
    print(f"pools: " + ', '.join(f"{k}={len(v)}" for k, v in P.items()))
    for dsl in ['dom', 'seq']:
        progs = list(programs(7, dsl))
        print(f"\n######## DSL_{dsl}: {len(progs)} programs with <= 7 tokens")
        for cname, (data, _) in conds.items():
            cons = [p for p in progs if consistent(p, data)]
            if not cons:
                print(f"  {cname:36s}: no consistent program <= 7")
                continue
            best = min(len(p) for p in cons)
            winners = [p for p in cons if len(p) == best]
            res = [(p, classify(p, P['TEST'])) for p in winners]
            nT = len(P['TEST'])
            Hbest = min((len(p) for p in cons if classify(p, P['TEST'])[0] == nT), default=None)
            nonH = min((len(p) for p in cons if classify(p, P['TEST'])[0] < nT), default=None)
            print(f"  {cname:36s}: min cost {best}; winners: " +
                  '; '.join(f"{' '.join(p)} -> H/L/O={h}/{l}/{o}" for p, (h, l, o) in res[:4]) +
                  (f" (+{len(res) - 4} more)" if len(res) > 4 else '') +
                  f"\n{'':40s}best all-H program cost={Hbest}, best non-H program cost={nonH}, margin={None if Hbest is None or nonH is None else nonH - Hbest}")
        print("  C6 oracle: H by construction")
    return 0


if __name__ == '__main__':
    sys.exit(main())
