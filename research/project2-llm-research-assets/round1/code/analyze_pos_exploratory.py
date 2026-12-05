#!/usr/bin/env python3
"""EXPLORATORY (post hoc, not pre-registered) robustness analysis for the POS experiment.
Adds controls that could proxy 06 reachability: min Hamming distance to K, number of K-neighbours at
distance 1, add-0.1 trigram lp, AR deviation depth (first physical A-slot at which the word leaves every
training prefix).  Also the within-shape design restricted to rows 10/13 (reach varies only with order)."""
import json, os, sys, random
from collections import defaultdict
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from analyze_pos import load, predictors, RAW
from a3_baseline_predictions import ngram_lp

R = 4
def feats(row, perm, v):
    P = predictors(row, perm); s = P['s']
    ham = [bin(v ^ u).count('1') for u in s]
    dev = R
    for j in range(R):
        mask = (1 << (j + 1)) - 1
        if not any((u & mask) == (v & mask) for u in s): dev = j; break
    return dict(minham=min(ham), n1=sum(h == 1 for h in ham), dev=dev)

_tri = {}
def tri(row, perm):
    if (row, perm) not in _tri:
        _tri[(row, perm)] = ngram_lp(predictors(row, perm)['s'], 3, 0.1)
    return _tri[(row, perm)]

def build(recs, ckpt, rows):
    data = []
    for r in recs:
        if r['row'] not in rows: continue
        P = predictors(r['row'], r['perm']); c = r['ckpt'][str(ckpt)]; U = P['unseen']
        rowsX = []
        for v in U:
            f = feats(r['row'], r['perm'], v)
            rowsX.append([1.0 if v in P['lam'] else 0.0, P['lpb'][v], tri(r['row'], r['perm'])[v], f['minham'], f['n1'], f['dev'], c['valid_lp'][v]])
        A = np.array(rowsX); A = A - A.mean(0)  # run-centering
        for x in A: data.append(((r['row'], r['seed']), x))
    return data

NAMES = ['reach', 'lp_bi', 'lp_tri', 'minham', 'n1', 'dev']
def fit(data, cols):
    X = np.array([d[1][cols] for d in data]); y = np.array([d[1][6] for d in data])
    sd = X.std(0); sd[sd == 0] = 1; X = X / sd
    X[:, 0] = X[:, 0] * sd[0]  # keep reach in raw (0/1 centered) units
    b, *_ = np.linalg.lstsq(X, y, rcond=None)
    r2 = 1 - ((y - X @ b) ** 2).sum() / (y ** 2).sum()
    return b, r2, sd

def boot(data, cols, B=2000, seed=1):
    by = defaultdict(list)
    for d in data: by[d[0]].append(d)
    cl = sorted(by); rng = random.Random(seed); bs = []
    for _ in range(B):
        samp = [d for c in (rng.choice(cl) for _ in cl) for d in by[c]]
        bs.append(fit(samp, cols)[0][0])
    bs.sort(); return [bs[int(.025 * B)], bs[int(.975 * B) - 1]]

if __name__ == '__main__':
    out = {}
    for arch in ('tf', 'gru', 'tfw2'):
        recs = load(arch)
        for rows, tag in (((9, 10, 12, 13), 'rows9_10_12_13'), ((10, 13), 'rows10_13_within_shape')):
            data = build(recs, 300, set(rows))
            if not data: continue
            for cols, mname in (([0, 1], 'reach+bi'), ([0, 1, 2], 'reach+bi+tri'), ([0, 1, 2, 3, 4, 5], 'reach+all'), ([1, 2, 3, 4, 5], 'all_no_reach')):
                b, r2, _ = fit(data, cols)
                res = dict(coef={NAMES[c]: float(x) for c, x in zip(cols, b)}, r2=float(r2), n=len(data))
                if 0 in cols: res['reach_ci95'] = boot(data, cols)
                out[f'{arch}|{tag}|{mname}'] = res
                print(arch, tag, mname, json.dumps({k: (round(v, 3) if isinstance(v, float) else v) for k, v in res.items() if k != 'coef'}), {k: round(v, 2) for k, v in res['coef'].items()})
    json.dump(out, open(os.path.join(RAW, '..', 'pos_exploratory.json'), 'w'), indent=1)
