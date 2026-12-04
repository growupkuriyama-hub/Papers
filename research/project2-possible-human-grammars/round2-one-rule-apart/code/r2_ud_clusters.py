#!/usr/bin/env python3
"""R2-E: UD three-verb clusters, extraction exactly as fixed in PREREG.md §3; metrics as in §4.
Usage: python3 -I r2_ud_clusters.py <dir containing UD_* treebank clones>
Writes code/out/r2_ud_clusters.json (aggregate counts only; up to 20 example sentence IDs per 213 for inspection)."""
import sys, os, glob, json, collections, itertools

def read_conllu(path):
    sent, sid = [], None
    with open(path, encoding='utf-8') as f:
        for line in f:
            line = line.rstrip('\n')
            if line.startswith('# sent_id'):
                sid = line.split('=', 1)[1].strip()
            elif not line:
                if sent: yield sid, sent
                sent, sid = [], None
            elif line.startswith('#'):
                continue
            else:
                c = line.split('\t')
                if '-' in c[0] or '.' in c[0]: continue
                feats = dict(kv.split('=', 1) for kv in c[5].split('|')) if c[5] != '_' else {}
                sent.append(dict(id=int(c[0]), form=c[1], lemma=c[2], upos=c[3], feats=feats, head=int(c[6]), deprel=c[7]))
    if sent: yield sid, sent

def extract(sent):
    out3, n4 = [], 0
    deps = collections.defaultdict(list)
    for t in sent: deps[t['head']].append(t)
    for v in sent:
        if v['upos'] not in ('VERB', 'AUX'): continue
        auxes = [d for d in deps[v['id']] if d['deprel'] in ('aux', 'aux:pass')]
        if any(d['deprel'] == 'cop' for d in deps[v['id']]): continue
        if len(auxes) == 3:
            ids = sorted([v['id']] + [a['id'] for a in auxes])
            if ids[-1] - ids[0] == 3: n4 += 1
            continue
        if len(auxes) != 2: continue
        ids = sorted([v['id']] + [a['id'] for a in auxes])
        if ids[-1] - ids[0] != 2: continue
        if v['feats'].get('VerbForm') == 'Fin': continue
        fin = [a for a in auxes if a['feats'].get('VerbForm') == 'Fin']
        if len(fin) != 1: continue
        lab = {fin[0]['id']: 1, [a for a in auxes if a is not fin[0]][0]['id']: 2, v['id']: 3}
        order = ''.join(str(lab[i]) for i in ids)
        out3.append((order, ' '.join(t['form'] for t in sent if t['id'] in ids)))
    return out3, n4

def swapdist(a, b):
    pa = {x: i for i, x in enumerate(a)}; s = [pa[x] for x in b]
    return sum(1 for i in range(len(s)) for j in range(i+1, len(s)) if s[i] > s[j])

def main(root):
    ORD = [''.join(p) for p in itertools.permutations('123')]
    res = {}
    for tb in sorted(glob.glob(os.path.join(root, 'UD_*'))):
        name = os.path.basename(tb)
        cnt = collections.Counter(); ex213 = []; n4 = 0
        for f in sorted(glob.glob(os.path.join(tb, '*.conllu'))):
            for sid, sent in read_conllu(f):
                o3, k4 = extract(sent); n4 += k4
                for o, words in o3:
                    cnt[o] += 1
                    if o == '213' and len(ex213) < 20: ex213.append((sid, words))
        N = sum(cnt.values())
        r = dict(head=os.popen(f'git -C {tb} rev-parse --short HEAD').read().strip(), N=N,
                 counts={o: cnt[o] for o in ORD}, n4_clusters=n4, examples_213=ex213)
        if N:
            r['share_213'] = cnt['213'] / N
            r['P1_pass(<=1%)'] = (cnt['213'] / N <= 0.01) if N >= 100 else 'N<100: undecidable'
            r['P1_falsified(>2%)'] = (cnt['213'] / N > 0.02) if N >= 100 else 'N<100'
            r['P2_f213_le_f312'] = cnt['213'] <= cnt['312']
            dom = max(ORD, key=lambda o: cnt[o])
            sw_pairs = [(a, b) for a in ORD for b in ORD if swapdist(dom, a) < swapdist(dom, b)]
            r['swap_model'] = dict(dominant=dom, pairs=len(sw_pairs), satisfied=sum(cnt[a] >= cnt[b] for a, b in sw_pairs))
            c_pairs = [(o, '213') for o in ORD if o != '213']
            r['c_model'] = dict(pairs=len(c_pairs), satisfied=sum(cnt[a] >= cnt[b] for a, b in c_pairs))
        res[name] = r
        print(name, {k: v for k, v in r.items() if k != 'examples_213'}, flush=True)
    os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out'), exist_ok=True)
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'r2_ud_clusters.json'), 'w'), indent=1, ensure_ascii=False)

if __name__ == '__main__':
    main(sys.argv[1])
