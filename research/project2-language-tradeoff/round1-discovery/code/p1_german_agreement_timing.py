#!/usr/bin/env python3
"""Pre-registered test (12 Part I): German OS rate under Nom/Acc syncretism, by agreement disambiguation and timing.
Usage: python3 -I p1_german_agreement_timing.py <UD treebank dir> [<UD treebank dir> ...]
Extraction and decision rules exactly as in 12 §3-4. Writes code/out/p1_<treebank>.json (aggregate counts only)."""
import sys, os, glob, json, random, collections

def read_conllu(path):
    sent = []
    with open(path, encoding='utf-8') as f:
        for line in f:
            line = line.rstrip('\n')
            if not line:
                if sent: yield sent
                sent = []
            elif line.startswith('#'):
                continue
            else:
                c = line.split('\t')
                if '-' in c[0] or '.' in c[0]: continue
                feats = dict(kv.split('=', 1) for kv in c[5].split('|')) if c[5] != '_' else {}
                sent.append(dict(id=int(c[0]), upos=c[3], feats=feats, head=int(c[6]), deprel=c[7]))
    if sent: yield sent

def unambiguous(np, deps):
    f = np['feats']
    if 'Gender' not in f or 'Number' not in f: return None
    if 'Masc' in f['Gender'].split(',') and f['Gender'] == 'Masc' and f['Number'] == 'Sing':
        return any(d['deprel'] in ('det', 'amod') for d in deps[np['id']])
    return False

def extract(path_glob):
    units = []
    for f in sorted(glob.glob(path_glob)):
        for sent in read_conllu(f):
            deps = collections.defaultdict(list)
            for t in sent: deps[t['head']].append(t)
            for h in sent:
                if h['upos'] != 'VERB': continue
                ch = deps[h['id']]
                if any(d['deprel'] in ('iobj', 'expl', 'csubj', 'ccomp') for d in ch): continue
                S = [d for d in ch if d['deprel'] == 'nsubj']; O = [d for d in ch if d['deprel'] == 'obj']
                if len(S) != 1 or len(O) != 1: continue
                S, O = S[0], O[0]
                if S['upos'] != 'NOUN' or O['upos'] != 'NOUN': continue
                if h['feats'].get('VerbForm') == 'Fin': fv = h
                else:
                    fins = [d for d in ch if d['deprel'] in ('aux', 'aux:pass') and d['feats'].get('VerbForm') == 'Fin']
                    if len(fins) != 1: continue
                    fv = fins[0]
                us, uo = unambiguous(S, deps), unambiguous(O, deps)
                if us is None or uo is None: continue
                if us or uo: cond = 'C'
                elif S['feats']['Number'] != O['feats']['Number']: cond = 'A'
                else: cond = 'B'
                timing = 'late' if fv['id'] > max(S['id'], O['id']) else 'early'
                units.append((timing, cond, O['id'] < S['id']))
    return units

def rates(units):
    r = {}
    for t in ('late', 'early'):
        for c in 'ABC':
            xs = [os_ for tt, cc, os_ in units if tt == t and cc == c]
            r[(t, c)] = (sum(xs), len(xs))
    return r

def R(r, t):
    p = {c: (r[(t, c)][0]/r[(t, c)][1] if r[(t, c)][1] else float('nan')) for c in 'ABC'}
    den = p['C'] - p['B']
    return (p['A'] - p['B'])/den if den else float('nan'), p

def main(dirs):
    for d in dirs:
        name = os.path.basename(d.rstrip('/'))
        units = extract(os.path.join(d, '*.conllu'))
        r = rates(units)
        out = {'treebank': name, 'head': os.popen(f'git -C {d} rev-parse --short HEAD').read().strip(), 'N_units': len(units),
               'counts': {f'{t}_{c}': {'OS': r[(t, c)][0], 'N': r[(t, c)][1]} for (t, c) in r}}
        rl, pl = R(r, 'late'); re, pe = R(r, 'early')
        out['P_OS'] = {'late': pl, 'early': pe}; out['R_late'] = rl; out['R_early'] = re
        random.seed(20261205)
        bl, be, bd = [], [], []
        for _ in range(2000):
            samp = [random.choice(units) for _ in units]
            rr = rates(samp); a, _ = R(rr, 'late'); b, _ = R(rr, 'early')
            if a == a and b == b: bl.append(a); be.append(b); bd.append(b - a)
        ci = lambda v: (sorted(v)[int(0.05*len(v))], sorted(v)[int(0.95*len(v))-1])
        out['CI90_R_late'] = ci(bl); out['CI90_R_early'] = ci(be); out['CI90_R_early_minus_late'] = ci(bd); out['n_boot_valid'] = len(bd)
        small = [k for k in ('late_A', 'late_B', 'early_A', 'early_B') if out['counts'][k]['N'] < 100]
        if small: verdict = f'UNDECIDABLE (denominator < 100 in {small})'
        else:
            lo, hi = out['CI90_R_early_minus_late']; llo, lhi = out['CI90_R_late']
            if lo > 0: verdict = 'supports H_on (R_early - R_late > 0)'
            elif llo > 0 and lhi >= 1 and llo <= 1: verdict = 'supports H_off (R_late CI contains 1, excludes 0)'
            else: verdict = 'inconclusive'
        out['verdict'] = verdict
        out['freezing_replication_P(OS|B)<P(OS|C)'] = {t: (out['P_OS'][t]['B'] < out['P_OS'][t]['C']) for t in ('late', 'early')}
        print(json.dumps(out, indent=1))
        json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', f'p1_{name}.json'), 'w'), indent=1)

if __name__ == '__main__':
    main(sys.argv[1:])
