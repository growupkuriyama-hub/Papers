"""Experiment B (11_EXPERIMENTS.md 0.4): learner A* and baselines on O0 strings of A+.
Generation of diagnostic questions: H / L / both / neither(C).  Evaluator builds H and L strings from DECLs."""
import itertools
import random
import sys
from collections import Counter
import grammar
from grammar import gen_sentence, is_diagnostic, h_question, l_question, TARGET_W, make_np_recognizer
from expA_invariants import sample, first_positive, invariant_space, reduce_basis, b_value, type_key
from expX_xhat import local_model, in_xhat
from expA2_selection import set_lexicon, s5_score

SEED = 20261204
QWORDS = None


def ballot_ok(u, w):
    s = 0
    for x in u:
        s += w.get(x, 0)
        if s > 0:
            return False
    return s == 0


def split_q(t, w):
    """Q: t = a + body + '?' ; return body."""
    return tuple(t[1:-1])


def learn_classes(train, w, use_q_subjects=True, decl=True):
    """Shared classes: subject fillers (DECL left of first positive), OBJ/EXIST fillers, and predicate fillers
    (DECL right of first positive).  Q subjects are not segmentable without the classes, so they are added only
    after the template is accepted (not needed here)."""
    xs, ys = [], []
    for t, _ in train:
        j = first_positive(t, w)
        if j is None:
            continue
        if t[0] == 'the' and t[-1] == '.' and decl:
            xs.append(tuple(t[:j]))
            if j + 1 < len(t) - 1:
                ys.append(tuple(t[j + 1:-1]))
        elif t[0] in ('I', 'there'):
            xs.append(tuple(t[j + 1:-1]))
    return local_model(xs), local_model(ys)


def make_member(model, w, constraints=True):
    B, S, E = model
    if constraints:
        return lambda u: in_xhat(u, B, S, E, w)
    return lambda u: len(u) > 0 and u[0] in S and u[-1] in E and ballot_ok(u, w)


def gen_q(body, X, Y):
    return any(X(body[:k]) and Y(body[k:]) for k in range(1, len(body)))


def q_template_ok(train, X, Y):
    qs = [t for t, _ in train if t[-1] == '?']
    ok = sum(gen_q(tuple(t[1:-1]), X, Y) for t in qs)
    return ok, len(qs)


def evaluate(cond, depth, seed, w=None):
    rng = random.Random(seed)
    train = sample(300, depth, rng)
    w = w or TARGET_W
    tests = []
    trng = random.Random(seed + 100)
    while len(tests) < 300:
        t, info = gen_sentence('DECL', 3, trng)
        if info['has_src']:
            tests.append((tuple(h_question(t, info)), tuple(l_question(t, info))))
    res = Counter()
    if cond == 'C0':
        Bs = set()
        for t, _ in train:
            Bs.update(zip(('<s>',) + tuple(t), tuple(t) + ('</s>',)))
        inloc = lambda s: all(p in Bs for p in zip(('<s>',) + s, s + ('</s>',)))
        for h, l in tests:
            res[(inloc(h), inloc(l))] += 1
        return res, ''
    if cond in ('C2', 'C4'):
        # no sharing: Q-only classes: subject = tokens after Agr up to the Q-internal VP start is unknown;
        # use the Q-only 2-local language of bodies with the counter condition.
        bodies = [tuple(t[1:-1]) for t, _ in train if t[-1] == '?']
        B, S, E = local_model(bodies)
        Z = lambda u: in_xhat(u, B, S, E, w)
        for h, l in tests:
            res[(Z(h[1:-1]), Z(l[1:-1]))] += 1
        return res, 'Q-only 2-local+counter'
    xm, ym = learn_classes(train, w)
    if cond == 'C1':
        X, Y = make_member(xm, w, False), make_member(ym, w, False)
    elif cond == 'C6':
        rec, _ = make_np_recognizer(False)
        X, Y = (lambda u: rec(list(u))), make_member(ym, w, True)
    else:   # C3, C5, C7
        X, Y = make_member(xm, w, True), make_member(ym, w, True)
    ok, n = q_template_ok(train, X, Y)
    note = f'shared template covers {ok}/{n} training questions'
    for h, l in tests:
        res[(gen_q(h[1:-1], X, Y), gen_q(l[1:-1], X, Y))] += 1
    return res, note


def label(c):
    out = Counter()
    for (h, l), k in c.items():
        out[{(True, False): 'H', (False, True): 'L', (True, True): 'H+L', (False, False): 'C'}[(h, l)]] += k
    return dict(out)


if __name__ == '__main__':
    for depth in (1, 2):
        for cond in ('C0', 'C1', 'C2', 'C3', 'C5', 'C6'):
            for s in range(3):
                r, note = evaluate(cond, depth, SEED + s)
                print(f"depth<={depth} {cond} seed+{s}: {label(r)}  {note}")
        sys.stdout.flush()
    # C7: learned w (principle S5) with base and enlarged lexica; every tied S5 winner is run
    for tag, args in (('base lexicon', (0, 0, 0)), ('enlarged lexicon', (8, 6, 6))):
        set_lexicon(*args)
        rng = random.Random(SEED)
        train = sample(150, 2, rng)
        vocab, ib, groups = invariant_space(train, 'T3')
        rows = reduce_basis(ib)
        reps = {g: next(t for t, _ in train if type_key(t, 'T3') == g) for g in groups}
        cands = []
        for coefs in itertools.product(range(-2, 3), repeat=len(rows)):
            if not any(coefs):
                continue
            v = [sum(c * r[i] for c, r in zip(coefs, rows)) for i in range(len(vocab))]
            wv = {vocab[i]: v[i] for i in range(len(vocab)) if v[i]}
            if wv.get('.', 0) or wv.get('?', 0) or any(b_value(t, wv) < 1 for t in reps.values()):
                continue
            cands.append(wv)
        sc = [s5_score(wv, train) for wv in cands]
        best = max(sc)
        winners = [wv for wv, s in zip(cands, sc) if s == best]
        agg = Counter()
        for wv in winners:
            r, note = evaluate('C3', 2, SEED, w=wv)
            agg[str(label(r))] += 1
        print(f"C7 {tag}: {len(winners)} tied S5 winners; C3 outcome per winner: {dict(agg)}")
