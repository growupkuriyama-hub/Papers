#!/usr/bin/env python3
"""R2-E (EXPLORATORY: Dryer data were already seen in Round 1).
1. Independent re-count of Dryer (2018) Table 1 (fresh code, not Round 1's).
2. Leave-one-family-out (LOFO) predictive log score of word-order models at the language level.
   Each language contributes its dominant order. Models (parameters fitted on training families by grid search):
     unif; class models (Mirror, Av213, Sep) with leak eps; exp-models p ∝ exp(-b f) for
     f in {c (non-separable handled by extra penalty g), inv_min, wfix, swap-from-1234/4321 (=inv_min)},
     stack cost p_M2a; tier model (free logit per tier 0..3).
3. Family-resampled bootstrap of tier means (languages per order type) and LOFO tier monotonicity.
Usage: python3 -I r2_dryer_models.py <dryerorder/cldf>   (seed 20261204 for the bootstrap)
"""
import csv, os, sys, json, math, random, itertools, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r2_a1_cost import formula_cost
from r2_processors import pcost

LAB = {'Dem': 1, 'Num': 2, 'A': 3, 'N': 4}
ALL = list(itertools.permutations(range(1, 5)))
def cont(p, pat):
    for idx in itertools.combinations(range(len(p)), len(pat)):
        s = [p[i] for i in idx]; o = sorted(s)
        if tuple(o.index(x)+1 for x in s) == pat: return True
    return False
def inv(p): return sum(1 for i in range(4) for j in range(i+1, 4) if p[i] > p[j])
def wfix(p):
    pos = {x: i for i, x in enumerate(p)}
    def blocks(S):
        ps = sorted(pos[x] for x in S); return 1 + sum(1 for a, b in zip(ps, ps[1:]) if b != a+1)
    return max(blocks(range(k, 5)) for k in range(1, 5))
FEAT = {p: dict(c=formula_cost(p), inv_min=min(inv(p), 6-inv(p)), wfix=wfix(p), m2a=pcost(p, 'M2a'),
                tier=(3 if formula_cost(p) is None else (0 if not cont(p, (2,1,3)) and not cont(p, (3,1,2)) else (1 if not cont(p, (2,1,3)) else 2))))
        for p in ALL}
CLASSES = {'Mirror': {p for p in ALL if FEAT[p]['tier'] == 0},
           'Av213': {p for p in ALL if FEAT[p]['tier'] <= 1},
           'Sep': {p for p in ALL if FEAT[p]['tier'] <= 2}}

def logp_class(C, eps):
    return {p: math.log((1-eps)/len(C)) if p in C else math.log(eps/(24-len(C))) for p in ALL}
def logp_exp(score):
    z = math.log(sum(math.exp(-score[p]) for p in ALL)); return {p: -score[p]-z for p in ALL}

def model_family():
    """returns dict name -> list of candidate parameterizations (each a dict p->logp)."""
    M = {'unif': [{p: math.log(1/24) for p in ALL}]}
    epsg = [10**(-k/4) for k in range(1, 25)]
    for n, C in CLASSES.items(): M[n] = [logp_class(C, e) for e in epsg]
    bg = [b/4 for b in range(0, 25)]
    for f in ('inv_min', 'wfix', 'm2a'):
        M['exp_'+f] = [logp_exp({p: b*FEAT[p][f] for p in ALL}) for b in bg]
    M['exp_c+nonsep'] = [logp_exp({p: (b*FEAT[p]['c'] if FEAT[p]['c'] is not None else g) for p in ALL}) for b in bg for g in [x/2 for x in range(0, 21)]]
    tg = [x/2 for x in range(0, 17)]
    M['tier_free'] = [logp_exp({p: (0, t1, t2, t3)[FEAT[p]['tier']] for p in ALL}) for t1 in tg for t2 in tg for t3 in tg]
    M['exp_wfix+c+nonsep'] = [logp_exp({p: a*FEAT[p]['wfix'] + (b*FEAT[p]['c'] if FEAT[p]['c'] is not None else g) for p in ALL})
                              for a in [x/2 for x in range(0, 13)] for b in [x/2 for x in range(0, 13)] for g in [x/2 for x in range(0, 17)]]
    return M

def main(cldf):
    codes = {r['ID']: r['Name'] for r in csv.DictReader(open(os.path.join(cldf, 'codes.csv')))}
    langs = {r['ID']: r for r in csv.DictReader(open(os.path.join(cldf, 'languages.csv')))}
    data = []
    for r in csv.DictReader(open(os.path.join(cldf, 'values.csv'))):
        if r['Parameter_ID'] == 'Table1':
            lg = langs[r['Language_ID']]
            data.append((tuple(LAB[x] for x in codes[r['Code_ID']].split('-')), lg['Family'] or ('ISO:'+lg['ID']), lg['Genus']))
    fams = sorted(set(f for _, f, _ in data)); gens = set(g for _, _, g in data)
    out = {'N_languages': len(data), 'N_families': len(fams), 'N_genera': len(gens)}
    # 1. recount
    L = collections.Counter(p for p, _, _ in data)
    out['recount'] = {''.join(map(str, p)): L[p] for p in ALL}
    for n, C in CLASSES.items():
        out[f'violations_{n}'] = dict(langs=sum(L[p] for p in ALL if p not in C),
                                     genera=len({g for p, _, g in data if p not in C}), families=len({f for p, f, _ in data if p not in C}))
    print('N langs/families/genera:', out['N_languages'], out['N_families'], out['N_genera'])
    for n in CLASSES: print('violations', n, out[f'violations_{n}'])
    # 2. LOFO log score
    M = model_family()
    lofo = {}
    byfam = collections.defaultdict(list)
    for p, f, _ in data: byfam[f].append(p)
    for name, cands in M.items():
        total = 0.0
        for f in fams:
            train = [p for ff in fams if ff != f for p in byfam[ff]]
            ctr = collections.Counter(train)
            best = max(cands, key=lambda lp: sum(k*lp[p] for p, k in ctr.items()))
            total += sum(best[p] for p in byfam[f])
        lofo[name] = total
    base = lofo['unif']
    out['LOFO_logscore'] = {k: round(v, 2) for k, v in sorted(lofo.items(), key=lambda kv: -kv[1])}
    print('LOFO total log score (higher is better; unif = %.1f):' % base)
    for k, v in sorted(lofo.items(), key=lambda kv: -kv[1]): print('  %-18s %9.2f  (Δ vs unif %+.1f)' % (k, v, v-base))
    # 3. family bootstrap of tier means (languages per order type)
    random.seed(20261204)
    tiers = {t: [p for p in ALL if FEAT[p]['tier'] == t] for t in range(4)}
    def tier_means(sample):
        c = collections.Counter(sample); return [sum(c[p] for p in tiers[t])/len(tiers[t]) for t in range(4)]
    obs = tier_means([p for p, _, _ in data])
    boots = []
    for _ in range(2000):
        fs = [random.choice(fams) for _ in fams]
        boots.append(tier_means([p for f in fs for p in byfam[f]]))
    def ci(i): v = sorted(b[i] for b in boots); return (round(v[50], 2), round(v[1949], 2))
    out['tier_means_obs'] = [round(x, 2) for x in obs]
    out['tier_means_family_bootstrap_95'] = [ci(i) for i in range(4)]
    out['P(t1>t2)'] = sum(b[1] > b[2] for b in boots)/len(boots)
    out['P(t2>t3)'] = sum(b[2] > b[3] for b in boots)/len(boots)
    out['P(t0>t1)'] = sum(b[0] > b[1] for b in boots)/len(boots)
    print('tier means (langs/order):', out['tier_means_obs'], 'bootstrap 95%:', out['tier_means_family_bootstrap_95'])
    print('P(t0>t1)=%.3f P(t1>t2)=%.3f P(t2>t3)=%.3f' % (out['P(t0>t1)'], out['P(t1>t2)'], out['P(t2>t3)']))
    # LOFO monotonicity of tiers 0>1>2
    mono = sum(1 for f in fams if (lambda m: m[0] > m[1] > m[2])(tier_means([p for ff in fams if ff != f for p in byfam[ff]])))
    out['LOFO_tier_monotone_0>1>2'] = f'{mono}/{len(fams)}'
    print('LOFO tier monotone 0>1>2 in', out['LOFO_tier_monotone_0>1>2'])
    out['features'] = {''.join(map(str, p)): {k: (v if v != float('inf') else 'inf') for k, v in FEAT[p].items()} for p in ALL}
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'r2_dryer_models.json'), 'w'), indent=1)

if __name__ == '__main__':
    main(sys.argv[1])
