"""EXPLORATORY (after corpus_r5): FIRST-finite baseline on the same test declaratives, and the share of
boundary failures that are subordinate-clause fragments (first token in a fixed list)."""
import sys, random
from collections import Counter
import corpus_r5 as C
from data_audit import analyse, feats
FRAG = {'because', 'if', 'when', 'so', 'cause', "'cause", 'cos', 'while', 'until', 'unless', 'whenever', 'before', 'after', 'as'}

def run(silver_dir):
    import glob, os
    paths = sorted(glob.glob(os.path.join(silver_dir, '*.conllu')))
    seen = set(); items = []
    for p in paths:
        for meta, toks in C.read_conllu_x(p):
            sid = meta.get('sent_id')
            if sid in seen: continue
            seen.add(sid)
            role = meta.get('speaker_role', '?')
            if any(r in role for r in C.CHILD_ROLES): continue
            if meta.get('corpus_name') in C.TRAIN_CORPORA: continue
            text = meta.get('text', '')
            a = analyse(toks, text)
            if a is None or not a.get('decl') or text.rstrip().endswith('?') or a.get('subj') is None: continue
            S, R = a['subj'], a['R']
            after = [m for m in a['markers'] if m['id'] > S['id']]
            m = after[0] if after else (R if R['upos'] == 'VERB' and feats(R).get('VerbForm') == 'Fin' else None)
            byid = {t['id']: t for t in toks}
            kept = [(t, C.role_weight(t, byid)) for t in toks if t['upos'] not in C.PUNCT]
            if len(kept) < 3 or m is None: continue
            st, _ = C.subj_type(C.kids_of(toks), S)
            items.append((kept, m['id'], st, text))
    res = Counter()
    for kept, mid, st, text in items:
        cx = st in ('CX_AUX', 'CX_NOAUX')
        first = next((t['id'] for t, x in kept if x == 1), None)
        s, fp = 0, None
        for t, x in kept:
            s += x
            if s > 0: fp = t['id']; break
        frag = kept[0][0]['form'].lower() in FRAG
        res['n'] += 1; res['n_cx'] += cx
        res['first_ok'] += first == mid; res['counter_ok'] += fp == mid
        res['cx_first_ok'] += cx and first == mid; res['cx_counter_ok'] += cx and fp == mid
        if fp != mid:
            res['counter_fail'] += 1; res['counter_fail_frag'] += frag
        if first != mid:
            res['first_fail'] += 1
        res['differ'] += first != fp
        res['differ_counter_right'] += first != fp and fp == mid
    n, c = res['n'], res['n_cx']
    print(f"items {n} (complex subjects {c})")
    print(f"FIRST-finite: {res['first_ok']}/{n} = {res['first_ok']/n:.3f}; complex subjects {res['cx_first_ok']}/{c} = {res['cx_first_ok']/c:.3f}")
    print(f"counter (W_role): {res['counter_ok']}/{n} = {res['counter_ok']/n:.3f}; complex subjects {res['cx_counter_ok']}/{c} = {res['cx_counter_ok']/c:.3f}")
    print(f"items where the two rules differ: {res['differ']}; counter right in {res['differ_counter_right']}")
    print(f"counter failures starting with a subordinator (fragment-type): {res['counter_fail_frag']}/{res['counter_fail']}")

if __name__ == '__main__':
    run(sys.argv[1])
