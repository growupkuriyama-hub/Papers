"""Round 4 experiment: probabilistic frame-class model (PFM) learner on O0 strings of the synthetic world A.
Spec: 10_EXPERIMENTS.md section 0 (committed before running).  Synthetic data only."""
import itertools
import math
import random
import sys
from collections import Counter, defaultdict

NS = ['key', 'boy', 'dog', 'cup']
NP_ = ['keys', 'boys', 'dogs', 'cups']
TRAIN_N = {'key', 'boy', 'dog', 'keys', 'boys', 'dogs'}     # cup/cups only in simple subjects
PREP = ['of', 'on']
PRED = ['here', 'red']
AGR = {'s': 'is', 'p': 'are'}
FEATS = ['fn', 'ln', 'cx', 'ax', 'th']
GROUPS = ['DECL', 'Q', 'OBJ', 'EXIST']


def noun(n, rng, train=True):
    pool = [x for x in (NS if n == 's' else NP_) if (x in TRAIN_N or not train)]
    return rng.choice(pool)


def simple(n, rng, train=True):
    return ['the', noun(n, rng, train)]


def complex_np(n, kind, m, rng, train=True):
    """kind: pp | orc (object relative, no Agr) | src (subject relative, contains Agr agreeing with head)."""
    head = simple(n, rng, train)
    if kind == 'pp':
        return head + [rng.choice(PREP)] + simple(m, rng, train)
    if kind == 'orc':
        return head + ['that'] + simple(m, rng, train) + ['saw']
    if kind == 'src':
        return head + ['that', rng.choice([AGR[n], 'can']), rng.choice(PRED)]
    raise ValueError


def sentence(group, filler, n, rng):
    a = rng.choice([AGR[n], 'can']) if group in ('DECL', 'Q') else AGR[n]
    p = rng.choice(PRED)
    if group == 'DECL':
        return filler + [a, p, '.']
    if group == 'Q':
        return [a] + filler + [p, '?']
    if group == 'OBJ':
        return ['I', 'saw'] + filler + ['.']
    if group == 'EXIST':
        return ['there', AGR[n]] + filler + ['.']


def segment(s):
    """O0 segmentation by edge-anchored frames: returns (group, agr, filler)."""
    if s[-1] == '.' and s[:2] == ['I', 'saw']:
        return 'OBJ', None, s[2:-1]
    if s[-1] == '.' and s[0] == 'there':
        return 'EXIST', s[1], s[2:-1]
    if s[-1] == '.':
        return 'DECL', s[-3], s[:-3]
    if s[-1] == '?':
        return 'Q', s[0], s[1:-2]
    raise ValueError(s)


def make_data(cond, rng, n_ax=15, rho=None, cx_decl=60, obj_v2=False):
    S = []
    for _ in range(1000):
        n = rng.choice('sp'); S.append(sentence('DECL', simple(n, rng, False), n, rng))
    for _ in range(500):
        n = rng.choice('sp'); S.append(sentence('Q', simple(n, rng, False), n, rng))
    for _ in range(300):
        n = rng.choice('sp'); S.append(sentence('OBJ', simple(n, rng, False), n, rng))
    if cond == 'C0':
        return S
    # complex subjects in DECL: number-matched; n_ax of them contain Agr (subject relatives)
    for i in range(cx_decl):
        n = rng.choice('sp')
        kind = 'src' if i < n_ax else rng.choice(['pp', 'orc'])
        S.append(sentence('DECL', complex_np(n, kind, n, rng), n, rng))
    if not obj_v2:
        for _ in range(60):
            n, m = rng.choice('sp'), rng.choice('sp')
            S.append(sentence('OBJ', complex_np(n, rng.choice(['pp', 'orc', 'src']), m, rng), n, rng))
    else:
        for _ in range(40):
            n, m = rng.choice('sp'), rng.choice('sp')
            S.append(sentence('OBJ', complex_np(n, rng.choice(['pp', 'orc']), m, rng), n, rng))
        for _ in range(max(1, n_ax // 10)):
            n = rng.choice('sp')
            S.append(sentence('OBJ', complex_np(n, 'src', n, rng), n, rng))
    nq = 6 if rho is None else int(round(rho * (cx_decl - n_ax) * 0.5))
    for _ in range(nq):
        n = rng.choice('sp'); S.append(sentence('Q', complex_np(n, rng.choice(['pp', 'orc']), n, rng), n, rng))
    if cond in ('C1',):
        return S
    for _ in range(8):
        n = rng.choice('sp'); m = 'p' if n == 's' else 's'
        S.append(sentence('Q', complex_np(n, rng.choice(['pp', 'orc']), m, rng), n, rng))
    for _ in range(4):
        n = rng.choice('sp'); m = 'p' if n == 's' else 's'
        S.append(sentence('EXIST', complex_np(n, rng.choice(['pp', 'orc']), m, rng), n, rng))
    if cond in ('C6', 'C6a'):
        for _ in range(4):
            n = rng.choice('sp'); m = 'p' if n == 's' else 's'
            S.append(complex_np(n, rng.choice(['pp', 'orc']), m, rng) + [AGR[n], rng.choice(PRED), '.'])
    if cond in ('C6', 'C6q'):
        n = rng.choice('sp'); S.append(sentence('Q', complex_np(n, 'src', n, rng), n, rng))
    return S


def learn_number(obs, oracle=False):
    """Noun number from simple DECL/Q fillers 'the n' followed/preceded by is/are (O0-derivable)."""
    if oracle:
        return {**{x: 's' for x in NS}, **{x: 'p' for x in NP_}}
    c = defaultdict(Counter)
    for g, a, f in obs:
        if g in ('DECL', 'Q') and len(f) == 2 and a in ('is', 'are'):
            c[f[1]][a] += 1
    return {w: ('s' if cc['is'] >= cc['are'] else 'p') for w, cc in c.items()}


def featurize(f, lam):
    nouns = [w for w in f if w in lam]
    return {'fn': lam[nouns[0]] if nouns else None, 'ln': lam[nouns[-1]] if nouns else None,
            'cx': len(f) > 2, 'ax': any(w in ('is', 'are', 'can') for w in f), 'th': 'that' in f}


def val(feat, chi):
    return tuple(feat[k] for k in chi)


def t1_cost(obs, chi, groups, n_tot):
    c = defaultdict(Counter)
    for g, a, ft in obs:
        if g in groups and a in ('is', 'are', 'can'):
            c[(g, val(ft, chi))][a] += 1
    nll = 0.0
    k = 0
    for cell, cc in c.items():
        tot = sum(cc.values())
        nll -= sum(x * math.log(x / tot) for x in cc.values())
        k += 2
    return nll + 0.5 * k * math.log(max(2, n_tot)) + len(chi) * math.log(len(FEATS)), c


def t2_cost(obs, chi, n_tot):
    c = defaultdict(Counter)
    for g, a, ft in obs:
        c[val(ft, chi)][g] += 1
    nll = 0.0
    k = 0
    for v, cc in c.items():
        tot = sum(cc.values())
        nll -= sum(x * math.log(x / tot) for x in cc.values())
        k += len(GROUPS) - 1
    return nll + 0.5 * k * math.log(max(2, n_tot)) + len(chi) * math.log(len(FEATS)), c


SUBSETS = [tuple(s) for r in range(len(FEATS) + 1) for s in itertools.combinations(FEATS, r)]


def fit(obs, mode):
    n = len(obs)
    if mode == 'uniform':
        best = []
        for chi in SUBSETS:
            c1, cells1 = t1_cost(obs, chi, ('DECL', 'Q', 'EXIST'), n)
            c2, cells2 = t2_cost(obs, chi, n)
            best.append((c1 + c2, chi, {g: chi for g in ('DECL', 'Q', 'EXIST')}, chi, cells1, cells2))
        best.sort(key=lambda x: x[0])
        return best
    # split: independent minimisation per component
    res = {}
    for g in ('DECL', 'Q', 'EXIST'):
        res[g] = sorted(((t1_cost(obs, chi, (g,), n)[0], chi) for chi in SUBSETS))
    res['T2'] = sorted(((t2_cost(obs, chi, n)[0], chi) for chi in SUBSETS))
    return res


def predict_agr(cells1, g, v):
    cc = cells1.get((g, v))
    if not cc or (cc['is'] == 0 and cc['are'] == 0):
        return 'tie'
    if cc['is'] == cc['are']:
        return 'tie'
    return 'is' if cc['is'] > cc['are'] else 'are'


def test_sets(rng, lam):
    DA, DQ = [], []
    for _ in range(200):
        n = rng.choice('sp'); m = 'p' if n == 's' else 's'
        kind = rng.choice(['pp', 'orc'])
        f = complex_np(n, kind, m, rng, train=False)
        if rng.random() < 0.5:   # depth 2
            f = f + [rng.choice(PREP)] + simple(m, rng, False)
        DA.append((f, n, m))
        DQ.append(complex_np(n, 'src', n, rng, train=False))
    return DA, DQ


def evaluate(cond, seed, mode=None, oracle_num=False):
    rng = random.Random(seed)
    S = make_data(cond if cond not in ('C3', 'C4', 'C5') else 'C2', rng)
    raw = [segment(s) for s in S]
    lam = learn_number(raw, oracle=oracle_num or cond == 'C3')
    obs = [(g, a, featurize(f, lam)) for g, a, f in raw]
    DA, DQ = test_sets(random.Random(seed + 1), lam)
    out = {}
    modes = [mode] if mode else ['uniform', 'split']
    if cond == 'C4':
        modes = ['split']
    if cond == 'C5':
        modes = ['uniform']
    for md in modes:
        if md == 'uniform':
            best = fit(obs, 'uniform')
            top = best[0]
            ties = [b for b in best if abs(b[0] - top[0]) < 1e-9]
            chi = top[1]
            _, cells1 = t1_cost(obs, chi, ('DECL', 'Q', 'EXIST'), len(obs))
            _, cells2 = t2_cost(obs, chi, len(obs))
            chis = {g: chi for g in ('DECL', 'Q', 'EXIST')}
            chi0 = chi
            margin = best[len(ties)][0] - top[0] if len(best) > len(ties) else float('nan')
            desc = f"chi={chi} (ties {len(ties)}: {[t[1] for t in ties]}, margin to next {margin:.2f} nats)"
        else:
            res = fit(obs, 'split')
            chis = {g: res[g][0][1] for g in ('DECL', 'Q', 'EXIST')}
            chi0 = res['T2'][0][1]
            ties = {g: sum(1 for x in res[g] if abs(x[0] - res[g][0][0]) < 1e-9) for g in ('DECL', 'Q', 'EXIST')}
            cells1 = {}
            for g in ('DECL', 'Q', 'EXIST'):
                _, c = t1_cost(obs, chis[g], (g,), len(obs))
                cells1.update(c)
            _, cells2 = t2_cost(obs, chi0, len(obs))
            desc = f"chi_DECL={chis['DECL']} (ties {ties['DECL']}), chi_Q={chis['Q']}, chi_EXIST={chis['EXIST']}, chi_T2={chi0}"
            # how many tied DECL readouts predict head vs nearest?
            best_decl = [x[1] for x in res['DECL'] if abs(x[0] - res['DECL'][0][0]) < 1e-9]
        agr = Counter()
        for f, n, m in DA:
            ft = featurize(f, lam)
            p = predict_agr(cells1, 'DECL', val(ft, chis['DECL']))
            agr['head' if p == AGR[n] else ('nearest' if p == AGR[m] else 'tie')] += 1
        aux = Counter()
        for f in DQ:
            ft = featurize(f, lam)
            cc = cells2.get(val(ft, chi0))
            if not cc:
                aux['tie'] += 1
            elif cc['Q'] > 0:
                aux['H'] += 1
            else:
                aux['C'] += 1
        extra = ''
        if md == 'uniform' and len(ties) > 1:
            alt = Counter()
            for t in ties:
                _, c = t1_cost(obs, t[1], ('DECL', 'Q', 'EXIST'), len(obs))
                r = Counter()
                for f, n, m in DA:
                    p = predict_agr(c, 'DECL', val(featurize(f, lam), t[1]))
                    r['head' if p == AGR[n] else ('nearest' if p == AGR[m] else 'tie')] += 1
                alt[max(r, key=r.get)] += 1
            extra = f"  [tied models by majority D_A prediction: {dict(alt)}]"
        if md == 'split':
            alt = Counter()
            for chi in best_decl:
                _, c = t1_cost(obs, chi, ('DECL',), len(obs))
                r = Counter()
                for f, n, m in DA:
                    p = predict_agr(c, 'DECL', val(featurize(f, lam), chi))
                    r['head' if p == AGR[n] else ('nearest' if p == AGR[m] else 'tie')] += 1
                alt[max(r, key=r.get)] += 1
            extra = f"  [tied DECL readouts by majority prediction: {dict(alt)}]"
        out[md] = (desc, dict(agr), dict(aux), extra)
    return out


def threshold(seed, obj_v2=False):
    rows = []
    for rho in (0.05, 0.14, 0.4):
        for n_ax in (5, 15, 40, 100, 300):
            picks = Counter()
            for r in range(5):
                rng = random.Random(seed + 100 * r)
                S = make_data('C2', rng, n_ax=n_ax, rho=rho, cx_decl=400 + n_ax, obj_v2=obj_v2)
                raw = [segment(s) for s in S]
                lam = learn_number(raw)
                obs = [(g, a, featurize(f, lam)) for g, a, f in raw]
                n = len(obs)
                best = min(SUBSETS, key=lambda chi: t2_cost(obs, chi, n)[0])
                picks['C (ax in chi)' if 'ax' in best else 'H (ax not in chi)'] += 1
                if obj_v2 and r == 0:
                    base = tuple(k for k in best if k != 'ax')
                    withax = tuple(sorted(set(base) | {'ax'}, key=FEATS.index))
                    d_nll = None
                    cb, _ = t2_cost(obs, base, n); ca, _ = t2_cost(obs, withax, n)
                    picks['dcost(with ax - without), seed0'] = round(ca - cb, 1)
            lam_exp = n_ax * rho * 0.5
            rows.append((rho, n_ax, lam_exp, dict(picks)))
    return rows


if __name__ == '__main__':
    seed = 20261204
    for cond in ('C0', 'C1', 'C2', 'C3', 'C4', 'C5', 'C6', 'C6a', 'C6q'):
        for s in range(3):
            res = evaluate(cond, seed + s)
            for md, (desc, agr, aux, extra) in res.items():
                print(f"{cond:4s} seed+{s} {md:7s} | {desc}\n      D_A agreement {agr}   D_Q fronting {aux}{extra}")
    print("C7 oracle: D_A head 200/200, D_Q H 200/200 by construction")
    print("\nThreshold experiment (T2 only; lambda = expected Q-frame observations of Agr-containing subjects under the merged class)")
    for rho, n_ax, lam_exp, picks in threshold(seed):
        print(f"  rho={rho:<5} n_ax={n_ax:<4} lambda={lam_exp:6.2f}  {picks}")
    print("\nThreshold experiment v2 (EXPLORATORY, added after v1: OBJ counts of Agr-containing fillers scaled with n_ax")
    print("so that only the Q-frame absence distinguishes them; dcost < 0 means the split (C) is cheaper)")
    for rho, n_ax, lam_exp, picks in threshold(seed, obj_v2=True):
        print(f"  rho={rho:<5} n_ax={n_ax:<4} lambda={lam_exp:6.2f}  {picks}")
