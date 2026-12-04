"""Experiment A (11_EXPERIMENTS.md 0.2, 0.3): exact affine-invariant space of Parikh vectors, enumeration of
integer invariants, boundary prediction by first positive prefix, selection principles S1-S4."""
import itertools
import random
import sys
from collections import Counter, defaultdict
import sympy as sp
from grammar import gen_sentence, is_diagnostic, TARGET_W

SEED = 20261204


def sample(n_per_kind, d, rng, diag_ok=False):
    out = []
    for kind in ('DECL', 'Q', 'OBJ', 'EXIST'):
        k = 0
        while k < n_per_kind:
            t, info = gen_sentence(kind, d, rng)
            if not diag_ok and is_diagnostic(t, info):
                continue
            out.append((t, info))
            k += 1
    return out


def type_key(t, regime):
    if regime == 'T1':
        return (t[0] if t[0] in ('I', 'there', 'the') else 'AGR*' if t[0] in ('is', 'are', 'can') else t[0], t[-1])
    if regime == 'T2':
        return t[-1]
    return 'ALL'


def invariant_space(train, regime):
    vocab = sorted({w for t, _ in train for w in t})
    idx = {w: i for i, w in enumerate(vocab)}
    groups = defaultdict(list)
    for t, _ in train:
        v = [0] * len(vocab)
        for w in t:
            v[idx[w]] += 1
        groups[type_key(t, regime)].append(v)
    rows = []
    for g, vs in groups.items():
        base = vs[0]
        for v in vs[1:]:
            d = [a - b for a, b in zip(v, base)]
            if any(d):
                rows.append(d)
    M = sp.Matrix(rows) if rows else sp.zeros(1, len(vocab))
    # remove duplicate rows cheaply via rref rank
    ns = M.nullspace()
    basis = [sp.Matrix(b) for b in ns]
    # make integer basis
    ib = []
    for b in basis:
        den = sp.ilcm(*[sp.fraction(x)[1] for x in b])
        ib.append(b * den)
    return vocab, ib, groups


def reduce_basis(ib):
    if not ib:
        return ib
    M = sp.Matrix.hstack(*ib).T  # rows = basis vectors
    R = M.rref()[0]
    rows = []
    for i in range(R.rows):
        r = R.row(i)
        if any(r):
            den = sp.ilcm(*[sp.fraction(x)[1] for x in r])
            rows.append([int(x * den) for x in r])
    return rows


def first_positive(t, w):
    s = 0
    for i, x in enumerate(t):
        s += w.get(x, 0)
        if s > 0:
            return i
    return None


def b_value(t, w):
    return sum(w.get(x, 0) for x in t)


def main():
    rng = random.Random(SEED)
    train = sample(150, 2, rng)
    eval_same = [s for s in sample(500, 2, random.Random(SEED + 7), diag_ok=True) if s[1]['kind'] == 'DECL']
    eval_deep = [s for s in sample(500, 4, random.Random(SEED + 8), diag_ok=True) if s[1]['kind'] == 'DECL']
    for regime in ('T1', 'T2', 'T3'):
        vocab, ib, groups = invariant_space(train, regime)
        rows = reduce_basis(ib)
        wt = [TARGET_W.get(w, 0) for w in vocab]
        in_space = sp.Matrix([wt]).T
        M = sp.Matrix(rows) if rows else None
        contains = M is not None and sp.Matrix.vstack(M, sp.Matrix([wt])).rank() == M.rank()
        print(f"== regime {regime}: types {len(groups)}, vocabulary {len(vocab)}, invariant-space dim {len(rows)}; target w* in space: {contains}")
        for r in rows:
            print("   basis:", {vocab[i]: r[i] for i in range(len(vocab)) if r[i]})
        # enumerate integer combinations
        if not rows:
            continue
        coef_range = range(-2, 3)
        cands = []
        for coefs in itertools.product(coef_range, repeat=len(rows)):
            if not any(coefs):
                continue
            v = [sum(c * r[i] for c, r in zip(coefs, rows)) for i in range(len(vocab))]
            w = {vocab[i]: v[i] for i in range(len(vocab)) if v[i]}
            bs = {g: b_value(next(t for t, _ in train if type_key(t, regime) == g), w) for g in groups}
            cands.append((w, bs))
        tot = Counter()
        for w, bs in cands:
            decl_b = [b for g, b in bs.items() if (g[0] == 'the' if isinstance(g, tuple) else True)]
            ok_same = all(first_positive(t, w) == info['main'] for t, info in eval_same)
            ok_deep = all(first_positive(t, w) == info['main'] for t, info in eval_deep)
            tot['correct_same_and_deep' if ok_same and ok_deep else ('correct_same_only' if ok_same else 'wrong')] += 1
        print(f"   integer candidates (coefficients in [-2,2]): {len(cands)}; boundary on DECL: {dict(tot)}")

        def principle(name, filt):
            pool = [(w, bs) for w, bs in cands if filt(w, bs)]
            if not pool:
                print(f"   {name}: no candidate")
                return None
            key = (lambda wb: sum(abs(x) for x in wb[0].values())) if name in ('S1', 'S3', 'S4') else (lambda wb: len(wb[0]))
            best = min(key(wb) for wb in pool)
            winners = [wb for wb in pool if key(wb) == best]
            preds = Counter()
            for w, bs in winners:
                ok_same = sum(first_positive(t, w) == info['main'] for t, info in eval_same)
                ok_deep = sum(first_positive(t, w) == info['main'] for t, info in eval_deep)
                preds[(ok_same, ok_deep)] += 1
            agree = len(set(tuple(sorted(w.items())) for w, _ in winners))
            print(f"   {name}: {len(winners)} tied minimal candidates (value {best}); boundary accuracy (same {len(eval_same)}, deep {len(eval_deep)}) per winner: {dict(preds)}")
            for w, bs in winners[:6]:
                print("      ", w, " b:", bs)
            return winners

        def ballot(w, bs):
            for t, _ in train:
                b = b_value(t, w)
                s = 0
                for x in t[:-1]:
                    s += w.get(x, 0)
                    if s > b:
                        return False
            return True
        pos = lambda w, bs: all(b >= 1 for b in bs.values())
        principle('S1', pos)
        principle('S2', pos)
        principle('S3', lambda w, bs: pos(w, bs) and ballot(w, bs))
        principle('S4', lambda w, bs: pos(w, bs) and ballot(w, bs) and w.get('.', 0) == 0 and w.get('?', 0) == 0)
    # Experiment A': H and L fillers under w*
    w = TARGET_W
    for name, f in (('H filler', 'the boy that is red'), ('L filler', 'the boy that red can')):
        toks = f.split()
        pre = []
        s = 0
        for x in toks:
            s += w.get(x, 0)
            pre.append(s)
        print(f"A' {name}: '{f}'  sum {s}  prefixes {pre}  Parikh(class) equal to the other: see 04 Lemma I0.3")


if __name__ == '__main__':
    main()
