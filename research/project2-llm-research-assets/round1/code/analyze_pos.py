#!/usr/bin/env python3
"""Pre-registered analysis for the POS experiment (06_PREREG.md)."""
import json, sys, os, random, math
from collections import defaultdict
sys.path.insert(0, os.path.dirname(__file__))
from ofet_audit_v32 import PAPER_ROWS, PERMS, transform_sample, laminar_reach, permute_vec
from a0_ngram_vs_laminar import ngram_closure
from a3_baseline_predictions import ngram_lp, horn_violating_abstract
import numpy as np

RAW = os.path.join(os.path.dirname(__file__), '..', 'results', 'raw')

_cache = {}
def predictors(row, perm):
    key = (row, perm)
    if key not in _cache:
        p = tuple(int(c) for c in perm)
        s = transform_sample(PAPER_ROWS[row - 1], p)
        lam = laminar_reach(s); bi = ngram_closure(s, 2); lpb = ngram_lp(s, 2, 0.1)
        unseen = [v for v in range(16) if v not in s]
        viol = set()
        if row in (10, 13):
            viol = {permute_vec(a, p) for a in horn_violating_abstract(row)}
        _cache[key] = dict(s=s, lam=lam, bi=bi, lpb=lpb, unseen=unseen, viol=viol, crossing=(row in (10, 13) and len(lam) == 12))
    return _cache[key]


def load(arch):
    recs = []
    for fn in os.listdir(RAW):
        if fn.startswith(f'pos_{arch}') and fn.endswith('.jsonl') and (arch != 'tfw2' or True):
            if arch == 'tf' and not fn.startswith('pos_tf.jsonl'): continue
            for l in open(os.path.join(RAW, fn)):
                recs.append(json.loads(l))
    return recs


def items(recs, ckpt, rows):
    out = []  # (cluster, run_id, y, reach, lpbi, row, cls)
    for rid, r in enumerate(recs):
        if r['row'] not in rows: continue
        c = r['ckpt'][str(ckpt)]; P = predictors(r['row'], r['perm'])
        ys = [c['valid_lp'][v] for v in P['unseen']]
        my = sum(ys) / len(ys); mb = sum(P['lpb'][v] for v in P['unseen']) / len(ys)
        mr = sum(1 for v in P['unseen'] if v in P['lam']) / len(ys)
        for v in P['unseen']:
            reach = 1 if v in P['lam'] else 0; bi = 1 if v in P['bi'] else 0
            cls = {(1, 0): 'a_reach_biEx', (0, 0): 'b_unreach_biEx', (0, 1): 'c_unreach_biIn', (1, 1): 'd_reach_biIn'}[(reach, bi)]
            out.append(dict(cl=(r['row'], r['seed']), run=rid, y=c['valid_lp'][v] - my, reach=reach - mr,
                            lpb=P['lpb'][v] - mb, cls=cls, row=r['row'], yraw=c['valid_lp'][v]))
    return out


def ols(data, sd_b):
    X = np.array([[d['reach'], d['lpb'] / sd_b] for d in data]); y = np.array([d['y'] for d in data])
    beta, *_ = np.linalg.lstsq(X, y, rcond=None)
    return beta


def h_a(recs, ckpt, rows=(9, 10, 12, 13), B=4000, seed=12345):
    data = items(recs, ckpt, set(rows))
    if not data: return None
    sd_b = float(np.std([d['lpb'] for d in data]))
    beta = ols(data, sd_b)
    byc = defaultdict(list)
    for d in data: byc[d['cl']].append(d)
    cls = sorted(byc); rng = random.Random(seed); bs = []
    for _ in range(B):
        samp = [d for c in (rng.choice(cls) for _ in cls) for d in byc[c]]
        bs.append(ols(samp, sd_b)[0])
    bs.sort()
    # simple-model R^2 comparison
    y = np.array([d['y'] for d in data]); Xb = np.array([[d['lpb']] for d in data]); Xr = np.array([[d['reach']] for d in data])
    def r2(X):
        b, *_ = np.linalg.lstsq(X, y, rcond=None); return 1 - ((y - X @ b) ** 2).sum() / (y ** 2).sum()
    return dict(n_items=len(data), n_clusters=len(cls), beta_reach=float(beta[0]), beta_bi_per_sd=float(beta[1]),
                ci95=[bs[int(0.025 * B)], bs[int(0.975 * B) - 1]], r2_bigram_only=float(r2(Xb)), r2_reach_only=float(r2(Xr)),
                r2_both=float(r2(np.hstack([Xr, Xb / sd_b]))))


def s1(recs, ckpt, B=4000, seed=7):
    per = defaultdict(lambda: {'x': [], 'n': []})
    for r in recs:
        if r['row'] not in (10, 13): continue
        c = r['ckpt'][str(ckpt)]; P = predictors(r['row'], r['perm'])
        rest = [v for v in P['unseen'] if v not in P['viol']]
        d = sum(c['valid_lp'][v] for v in P['viol']) / 4 - sum(c['valid_lp'][v] for v in rest) / len(rest)
        per[(r['row'], r['seed'])]['x' if P['crossing'] else 'n'].append(d)
    Ds = {k: sum(v['x']) / len(v['x']) - sum(v['n']) / len(v['n']) for k, v in per.items() if v['x'] and v['n']}
    vals = list(Ds.values()); rng = random.Random(seed)
    if not vals: return None
    bs = sorted(sum(rng.choice(vals) for _ in vals) / len(vals) for _ in range(B))
    byrow = {row: float(np.mean([v for (rr, _), v in Ds.items() if rr == row])) for row in (10, 13)}
    return dict(mean_D=float(np.mean(vals)), ci95=[bs[int(.025 * B)], bs[int(.975 * B) - 1]], n_units=len(vals),
                D_by_row=byrow, n_negative=sum(v < 0 for v in vals))


def s3(recs, ckpt):
    data = items(recs, ckpt, {9, 10, 12, 13})
    agg = defaultdict(list)
    for d in data: agg[d['cls']].append(d['y'])
    return {k: dict(n=len(v), mean_centered_lp=float(np.mean(v)), se=float(np.std(v) / math.sqrt(len(v)))) for k, v in sorted(agg.items())}


def s4(recs, ckpt):
    tl = [r['ckpt'][str(ckpt)]['train_loss'] for r in recs]
    inv = [r['ckpt'][str(ckpt)]['invalid_lp_mean'] for r in recs]
    unseen = []; bh = []; seen_lp = []
    for r in recs:
        P = predictors(r['row'], r['perm']); c = r['ckpt'][str(ckpt)]
        unseen += [c['valid_lp'][v] for v in P['unseen']]; bh += [c['valid_lp_bhalf'][v] for v in P['unseen']]
        seen_lp += [c['valid_lp'][v] for v in P['s']]
    return dict(n_runs=len(recs), nonconverged=sum(t > 0.25 for t in tl), mean_train_loss=float(np.mean(tl)),
                mean_lp_seen=float(np.mean(seen_lp)), mean_lp_unseen_valid=float(np.mean(unseen)),
                mean_lp_invalid=float(np.mean(inv)), mean_bhalf_lp_unseen=float(np.mean(bh)),
                frac_unseen_bhalf_gt_log_half=float(np.mean([b > math.log(0.5) for b in bh])))


if __name__ == '__main__':
    out = {}
    for arch in ('tf', 'gru', 'tfw2'):
        recs = load(arch)
        if not recs: continue
        out[arch] = {}
        for ck in (300, 100):
            out[arch][ck] = dict(H_A=h_a(recs, ck), S1=s1(recs, ck), S3=s3(recs, ck), S4=s4(recs, ck))
    json.dump(out, open(os.path.join(RAW, '..', 'pos_analysis.json'), 'w'), indent=1)
    for arch, v in out.items():
        for ck, w in v.items():
            print(f'== {arch} ckpt {ck}')
            for k, x in w.items(): print('  ', k, json.dumps(x))
