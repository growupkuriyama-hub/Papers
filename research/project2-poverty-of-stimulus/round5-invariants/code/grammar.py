"""World A+ (11_EXPERIMENTS.md 0.1).  Generators return (tokens, info) where info is EVALUATOR-ONLY
annotation (main Agr index, subject span, head number, last-noun number).  Learners must not read info."""
import random

NS, NP_ = ['key', 'boy'], ['keys', 'boys']
P = ['of', 'on']
AGR = {'s': ['is', 'can'], 'p': ['are', 'can']}
PRED = ['here', 'red']
NUM = {**{w: 's' for w in NS}, **{w: 'p' for w in NP_}}
TARGET_W = {'that': -1, 'is': 1, 'are': 1, 'can': 1, 'saw': 1}


def noun(n, rng):
    return rng.choice(NS if n == 's' else NP_)


def gen_np(n, d, rng, allow_src=True, p_exp=0.5):
    """NP_n with at most d further expansions (PP / RC) along the spine and inside."""
    toks = ['the', noun(n, rng)]
    has_src = False
    budget = d
    while budget > 0 and rng.random() < p_exp:
        budget -= 1
        kind = rng.choice(['pp', 'orc'] + (['src'] if allow_src else []))
        if kind == 'pp':
            inner, hs = gen_np(rng.choice('sp'), budget, rng, allow_src, p_exp)
            toks += [rng.choice(P)] + inner
            has_src |= hs
        elif kind == 'orc':
            inner, hs = gen_np(rng.choice('sp'), budget, rng, allow_src, p_exp)
            toks += ['that'] + inner + ['saw']
            has_src |= hs
        else:
            toks += ['that', rng.choice(AGR[n]), rng.choice(PRED)]
            has_src = True
    return toks, has_src


def gen_vp(d, rng, p_exp=0.5):
    r = rng.random()
    if d <= 0 or r < 0.5:
        return [rng.choice(PRED)]
    if r < 0.8:
        inner, _ = gen_np(rng.choice('sp'), d - 1, rng, True, p_exp)
        return ['see'] + inner
    n = rng.choice('sp')
    subj, _ = gen_np(n, d - 1, rng, True, p_exp)
    return ['think', 'that'] + subj + [rng.choice(AGR[n])] + gen_vp(d - 1, rng, p_exp)


def nums(toks):
    return [NUM[w] for w in toks if w in NUM]


def gen_sentence(kind, d, rng, n=None, allow_src=True, p_exp=0.5, mismatch=None):
    n = n or rng.choice('sp')
    for _ in range(1000):
        subj, has_src = gen_np(n, d, rng, allow_src, p_exp)
        ns = nums(subj)
        mm = ns[0] != ns[-1]
        if mismatch is None or mm == mismatch:
            break
    if kind == 'DECL':
        a = rng.choice(AGR[n])
        toks = subj + [a] + gen_vp(d, rng, p_exp) + ['.']
        info = dict(main=len(subj), subj=(0, len(subj)))
    elif kind == 'Q':
        a = rng.choice(AGR[n])
        toks = [a] + subj + gen_vp(d, rng, p_exp) + ['?']
        info = dict(main=0, subj=(1, 1 + len(subj)))
    elif kind == 'OBJ':
        toks = ['I', 'saw'] + subj + ['.']
        info = dict(main=1, subj=(2, 2 + len(subj)))
    else:
        a = AGR[n][0]
        toks = ['there', a] + subj + ['.']
        info = dict(main=1, subj=(2, 2 + len(subj)))
    info.update(kind=kind, has_src=has_src, mismatch=mm, head=n, agr=toks[info['main']])
    return toks, info


def is_diagnostic(toks, info):
    if info['kind'] == 'Q' and info['has_src']:
        return 'D_Q'
    if info['kind'] == 'DECL' and info['mismatch'] and info['agr'] in ('is', 'are'):
        return 'D_A'
    return None


def l_question(toks, info):
    """L-type question from a DECL: front the FIRST Agr token (evaluator constructs it)."""
    agr_set = set(AGR['s'] + AGR['p'])
    i = next(k for k, w in enumerate(toks) if w in agr_set)
    return [toks[i]] + toks[:i] + toks[i + 1:-1] + ['?']


def h_question(toks, info):
    m = info['main']
    return [toks[m]] + toks[:m] + toks[m + 1:-1] + ['?']


# ---------- evaluator's recogniser for L(NP) (number-neutral and number-aware) ----------
from functools import lru_cache


def make_np_recognizer(number_aware=False):
    def cat(w):
        if w == 'the': return 'D'
        if w in NUM: return 'N'
        if w in P: return 'P'
        if w == 'that': return 'H'
        if w in ('is', 'are', 'can'): return 'A'
        if w in PRED: return 'R'
        if w == 'saw': return 'S'
        return '?'

    def rec(toks):
        toks = tuple(toks)

        @lru_cache(maxsize=None)
        def np(i, j):  # returns frozenset of numbers n such that toks[i:j] in L(NP_n)
            out = set()
            if j - i == 2 and toks[i] == 'the' and toks[i + 1] in NUM:
                out.add(NUM[toks[i + 1]])
            for k in range(i + 2, j):
                left = np(i, k)
                if not left:
                    continue
                # PP
                if toks[k] in P and np(k + 1, j):
                    out |= left
                # subject RC: that Agr Pred
                if j - k == 3 and toks[k] == 'that' and toks[k + 1] in ('is', 'are', 'can') and toks[k + 2] in PRED:
                    a = toks[k + 1]
                    for n in left:
                        if not number_aware or a == 'can' or (a == 'is') == (n == 's'):
                            out.add(n)
                # object RC: that NP saw
                if toks[k] == 'that' and toks[j - 1] == 'saw' and j - 1 > k + 1 and np(k + 1, j - 1):
                    out |= left
            return frozenset(out)

        return bool(np(0, len(toks)))

    return rec, cat
