r"""Exp 1: exact (length-bounded) closures by context shape in grammar F.

For a context family C, Cl_C(Y0) = { u : l u r in L for all (l,r) in Ctx_L(Y0) cap C },
Ctx_L(Y0) = contexts shared by every simple NP y in Y0 = {the N}.
Exactness: contexts with |l|+|r| <= K, candidates with |u| <= LMAX-K, L enumerated up to LMAX,
so every membership test l u r in L is decided exactly.

Shapes: INIT (l = empty), FIN (r = empty), INT (both nonempty); sub-shapes of INT:
 SUBJ_INT (r starts with an Aux: embedded/relative-clause subject positions),
 OBJ_INT  (l ends with a transitive verb, r nonempty).
Reports Cl_C \ X classified as: E (complement wrapper "...Vc that" + NP),
K (coordination wrapper "NP and S..."), OTHER; and X \ Cl_C (missing NPs).
Also: the pooled closure Cl_{INIT u FIN}, the target-only closure (question contexts with
only simple-subject questions observed), and the POSS / LDX variants.
"""
import sys
import time
from collections import defaultdict
from fgrammar import make_grammar, enumerate_lang, all_of

import os
LMAX = int(os.environ.get('LMAX', 12))
K = int(os.environ.get('KCTX', 5))


def substrings(L, maxlen):
    out = set()
    for w in L:
        for i in range(len(w)):
            for j in range(i + 1, min(len(w), i + maxlen) + 1):
                out.add(w[i:j])
    return out


def contexts_of(L, y, K):
    ctx = set()
    m = len(y)
    for w in L:
        if len(w) - m > K:
            continue
        for i in range(len(w) - m + 1):
            if w[i:i + m] == y:
                ctx.add((w[:i], w[i + m:]))
    return ctx


def shape(c, aux, vt):
    l, r = c
    if not l and not r:
        return 'EMPTY'
    if not l:
        return 'INIT'
    if not r:
        return 'FIN'
    if r[0] in aux:
        return 'SUBJ_INT'
    if l[-1] in vt:
        return 'OBJ_INT'
    return 'OTHER_INT'


def classify(u, X):
    if u in X:
        return 'NP'
    s = ' '.join(u)
    if 'that' in u and 'and' not in u:
        return 'E'
    if 'and' in u:
        return 'K'
    return 'OTHER'


def closure(cands, ctxs, L):
    return {u for u in cands if all((l + u + r) in L for (l, r) in ctxs)}


def run(name, G, start='U', extra_target=None):
    t0 = time.time()
    tab = enumerate_lang(G, LMAX)
    L = all_of(tab, start)
    X = all_of(tab, 'NP')
    Y0 = sorted(u for u in X if len(u) == 2)
    cands = {u for u in substrings(L, LMAX - K)}
    ctx = None
    for y in Y0:
        c = contexts_of(L, y, K)
        ctx = c if ctx is None else ctx & c
    by = defaultdict(set)
    for c in ctx:
        by[shape(c, G['Aux'] and [a[0] for a in G['Aux']], [v[0] for v in G['Vt']])].add(c)
    Xb = {u for u in X if len(u) <= LMAX - K}
    print(f"\n=== {name}: |L(<= {LMAX})|={len(L)}, |X(<= {LMAX - K})|={len(Xb)}, |Ctx(Y0)|={len(ctx)}, "
          f"shapes={ {k: len(v) for k, v in by.items()} }  ({time.time() - t0:.1f}s)")
    fams = {
        'INIT': by['INIT'], 'FIN': by['FIN'], 'SUBJ_INT': by['SUBJ_INT'], 'OBJ_INT': by['OBJ_INT'], 'PUT_INT(OTHER_INT)': by['OTHER_INT'],
        'INIT+FIN': by['INIT'] | by['FIN'], 'ALL': ctx,
        'c_I only': {((), ('can', 'swim'))} & ctx,
        'c_F only': {(('the', 'boy', 'can', 'see'), ())} & ctx,
        'c_I+c_F': {((), ('can', 'swim')), (('the', 'boy', 'can', 'see'), ())} & ctx,
    }
    res = {}
    for fname, C in fams.items():
        if not C:
            print(f"  {fname:20s}: (no contexts of this shape)")
            continue
        cl = closure(cands, C, L)
        extra = cl - Xb
        miss = Xb - cl
        kinds = defaultdict(int)
        ex = {}
        for u in extra:
            k = classify(u, X)
            kinds[k] += 1
            if k not in ex or len(u) < len(ex[k]):
                ex[k] = u
        res[fname] = (len(cl), len(extra), len(miss))
        print(f"  {fname:20s}: |C|={len(C):5d} |Cl|={len(cl):5d} extra={len(extra):5d} {dict(kinds)} "
              f"missingNP={len(miss)}" + ''.join(f"\n      e.g. {k}: {' '.join(v)}" for k, v in sorted(ex.items()))
              + (f"\n      missing e.g.: {' '.join(min(miss, key=len))}" if miss else ''))
    return res, L, X


def main():
    ok = True
    res, L, X = run('F (core)', make_grammar())
    ok &= res['INIT'][1] > 0 and res['FIN'][1] > 0 and res['INIT+FIN'][1] == 0 and res['INIT+FIN'][2] == 0
    ok &= res['c_I+c_F'][1] == 0 and res['c_I+c_F'][2] == 0
    # target-only: questions observed only with simple subjects; contexts of Y0 in that language
    G = make_grammar()
    tab = enumerate_lang(G, LMAX)
    Qobs = {w for w in all_of(tab, 'Q') if w[1:3] in {('the', 'boy'), ('the', 'girl')} and
            ('who' not in w[1:4])}
    Qobs = {w for w in Qobs if not (len(w) > 3 and w[3] == 'who')}
    Xb = {u for u in X if len(u) <= LMAX - K}
    ctxq = None
    for y in [('the', 'boy'), ('the', 'girl')]:
        c = contexts_of(Qobs, y, K)
        ctxq = c if ctxq is None else ctxq & c
    clq = closure({u for u in substrings(L | Qobs, LMAX - K)}, ctxq, Qobs)
    print(f"\n=== target-only (simple-subject questions only): |Cl|={len(clq)}, complex NPs included="
          f"{len({u for u in clq if u in Xb and len(u) > 2})} of {len({u for u in Xb if len(u) > 2})}")
    ok &= len({u for u in clq if u in Xb and len(u) > 2}) == 0
    res2, _, _ = run('F + POSS (weight-restricted possessive)', make_grammar(poss=True))
    ok &= res2['ALL'][2] > 0  # pooling the possessive context loses complex NPs
    res3, _, _ = run('F + LDX (long-distance object relatives)', make_grammar(ldx=True))
    res4, _, _ = run('F + PUT (interior object position)', make_grammar(put=True))
    ok &= all(res4[k][1] == 0 and res4[k][2] == 0 for k in ('OBJ_INT', 'PUT_INT(OTHER_INT)') if k in res4) and res4['INIT'][1] > 0 and res4['FIN'][1] > 0
    print("\nALL CHECKS PASSED" if ok else "\nCHECK FAILED")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
