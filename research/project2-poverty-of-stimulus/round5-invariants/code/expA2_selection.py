"""EXPLORATORY (added after expA): (1) robustness of the pre-committed principle S4 to lexicon sizes;
(2) a new data-only principle S5 (cross-frame filler sharing), defined without the main-clause position.

S5: for a candidate w (end marks weight 0, b_g >= 1 for all types), cut every training sentence at its first
positive prefix j into LEFT = t[:j] and RIGHT = t[j+1:-1].  Score = number of distinct non-empty strings that
occur both as a LEFT of some sentence and as a RIGHT of some (other-type or same-type) sentence.  Choose max
score; ties reported."""
import itertools
import random
import sys
from collections import Counter
import sympy as sp
import grammar
from expA_invariants import sample, invariant_space, reduce_basis, first_positive, b_value, type_key

SEED = 20261204


def set_lexicon(n_aux_extra=0, n_noun_extra=0, n_pred_extra=0):
    grammar.NS[:] = ['key', 'boy'] + [f'ns{i}' for i in range(n_noun_extra)]
    grammar.NP_[:] = ['keys', 'boys'] + [f'np{i}' for i in range(n_noun_extra)]
    grammar.NUM.clear()
    grammar.NUM.update({**{w: 's' for w in grammar.NS}, **{w: 'p' for w in grammar.NP_}})
    extra = [f'aux{i}' for i in range(n_aux_extra)]
    grammar.AGR['s'] = ['is', 'can'] + extra
    grammar.AGR['p'] = ['are', 'can'] + extra
    grammar.PRED[:] = ['here', 'red'] + [f'pred{i}' for i in range(n_pred_extra)]
    tw = {'that': -1, 'saw': 1}
    for a in set(grammar.AGR['s'] + grammar.AGR['p']):
        tw[a] = 1
    return tw


def s5_score(w, train):
    lefts, rights = set(), set()
    for t, _ in train:
        j = first_positive(t, w)
        if j is None:
            continue
        if j > 0:
            lefts.add(tuple(t[:j]))
        if j + 1 < len(t) - 1:
            rights.add(tuple(t[j + 1:-1]))
    return len(lefts & rights)


def run(tag, n_aux_extra=0, n_noun_extra=0, n_pred_extra=0, regime='T3', coef=2):
    target = set_lexicon(n_aux_extra, n_noun_extra, n_pred_extra)
    rng = random.Random(SEED)
    train = sample(150, 2, rng)
    ev = [s for s in sample(400, 3, random.Random(SEED + 9), diag_ok=True) if s[1]['kind'] == 'DECL']
    vocab, ib, groups = invariant_space(train, regime)
    rows = reduce_basis(ib)
    reps = {g: next(t for t, _ in train if type_key(t, regime) == g) for g in groups}
    cands = []
    for coefs in itertools.product(range(-coef, coef + 1), repeat=len(rows)):
        if not any(coefs):
            continue
        v = [sum(c * r[i] for c, r in zip(coefs, rows)) for i in range(len(vocab))]
        w = {vocab[i]: v[i] for i in range(len(vocab)) if v[i]}
        if w.get('.', 0) or w.get('?', 0):
            continue
        if any(b_value(t, w) < 1 for t in reps.values()):
            continue
        cands.append(w)
    acc = lambda w: sum(first_positive(t, w) == info['main'] for t, info in ev) / len(ev)
    l1 = lambda w: sum(abs(x) for x in w.values())
    out = [f"== {tag}: |Agr class| {len(set(grammar.AGR['s'] + grammar.AGR['p']))}, nouns {len(grammar.NUM)}, preds {len(grammar.PRED)}, "
           f"dim {len(rows)}, candidates with end marks 0 and b>=1: {len(cands)}"]
    m = min(l1(w) for w in cands)
    s4 = [w for w in cands if l1(w) == m]
    out.append(f"   S4-type (min L1, ballot not applied): {len(s4)} winners, L1 {m}, accuracy {[round(acc(w), 3) for w in s4][:5]}, target L1 {l1(target)}")
    for w in s4[:3]:
        out.append(f"      {w}")
    sc = {id(w): s5_score(w, train) for w in cands}
    best = max(sc.values())
    s5 = [w for w in cands if sc[id(w)] == best]
    out.append(f"   S5 (max cross-frame sharing): {len(s5)} winners, score {best}, accuracy {sorted(set(round(acc(w), 3) for w in s5))}, target score {s5_score(target, train)}")
    for w in s5[:3]:
        out.append(f"      {w}")
    return out


if __name__ == '__main__':
    for args in [('base', 0, 0, 0), ('more aux (8 extra)', 8, 0, 0), ('more nouns (6 extra each)', 0, 6, 0),
                 ('more preds (6 extra)', 0, 0, 6), ('more aux and nouns', 8, 6, 6)]:
        for line in run(*args):
            print(line)
        sys.stdout.flush()
