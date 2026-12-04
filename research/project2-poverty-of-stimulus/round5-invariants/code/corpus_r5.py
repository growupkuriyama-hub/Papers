"""Round 5 corpus check of the clause-counter invariant on adult declaratives (UD-CHILDES silver c313f5f).
PRE-COMMITTED DEFINITIONS (committed before the first run).

Units: Round 4 conventions (dedup by sent_id, adult = not CHILD_ROLES).  Clause analysis: Round 3 `analyse`.
Declarative = analyse(...)['decl'] and text does not end with '?' (same as Round 4 DECL, existentials included).
Evaluator's main finite position m = index of the first finite marker of the root after the subject (Round 4 V),
or the root itself if it is a finite VERB (VerbForm=Fin) with no marker.  Utterances without m are 'no finite main'.

Weights (two versions):
 W_role (researcher-side, Level 0): +1 for every token with VerbForm=Fin (AUX or VERB); -1 for every token that
   is a clause opener: upos SCONJ, or a relativizer (PronType=Rel, or form in {that, who, which} with a head whose
   deprel is acl:relcl); 0 otherwise.
 W_form (form-based, the kind of weight a learner could hold): for each lower-cased form, +1 if it is finite in more
   than half of its adult occurrences, -1 if it is a clause opener (as above) in more than half, else 0.
   Computed from ALL adult utterances of the training corpora (see split).
Split: corpora Brown, Kuczaj, Weist, Braunwald (train: W_form is estimated here) vs Providence, Thomas (test).
Metrics on test declaratives with >= 3 tokens (punctuation excluded):
  total_ok  = sum of weights == 1;
  first_pos = first index with prefix sum > 0;  boundary_ok = first_pos == m;
  reported overall and for subjects with a post-head modifier (Round 4 CX types).
Samples: 30 boundary failures per weight version (seed 20261204) for manual description.
"""
import glob
import os
import random
import sys
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'round3-emergence', 'code'))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'round4-necessary-bias', 'code'))
from data_audit import analyse, feats, CHILD_ROLES  # noqa: E402
from corpus_r4 import read_conllu_x, kids_of, subj_type  # noqa: E402

TRAIN_CORPORA = {'Brown', 'Kuczaj', 'Weist', 'Braunwald'}
PUNCT = {'PUNCT'}


def role_weight(t, toks_by_id):
    f = feats(t)
    if f.get('VerbForm') == 'Fin' and t['upos'] in ('AUX', 'VERB'):
        return 1
    if t['upos'] == 'SCONJ':
        return -1
    if f.get('PronType') == 'Rel':
        return -1
    if t['form'].lower() in ('that', 'who', 'which'):
        h = toks_by_id.get(t['head'])
        if h is not None and h['deprel'] == 'acl:relcl':
            return -1
    return 0


def main(silver_dir):
    paths = sorted(glob.glob(os.path.join(silver_dir, '*.conllu')))
    seen = set()
    form_stats = defaultdict(Counter)
    test_items = []
    for p in paths:
        for meta, toks in read_conllu_x(p):
            sid = meta.get('sent_id')
            if sid in seen:
                continue
            seen.add(sid)
            role = meta.get('speaker_role', '?')
            if any(r in role for r in CHILD_ROLES):
                continue
            corp = meta.get('corpus_name', '?')
            byid = {t['id']: t for t in toks}
            rw = [role_weight(t, byid) for t in toks]
            if corp in TRAIN_CORPORA:
                for t, x in zip(toks, rw):
                    form_stats[t['form'].lower()][x] += 1
                continue
            text = meta.get('text', '')
            a = analyse(toks, text)
            if a is None or not a.get('decl') or text.rstrip().endswith('?') or a.get('subj') is None:
                continue
            S, R = a['subj'], a['R']
            after = [m for m in a['markers'] if m['id'] > S['id']]
            if after:
                m = after[0]
            elif R['upos'] == 'VERB' and feats(R).get('VerbForm') == 'Fin':
                m = R
            else:
                m = None
            kept = [(t, x) for t, x in zip(toks, rw) if t['upos'] not in PUNCT]
            if len(kept) < 3:
                continue
            st, _ = subj_type(kids_of(toks), S)
            test_items.append((kept, m['id'] if m else None, st, text))
    wform = {}
    for f, c in form_stats.items():
        n = sum(c.values())
        if c[1] > n / 2:
            wform[f] = 1
        elif c[-1] > n / 2:
            wform[f] = -1
    res = {'role': Counter(), 'form': Counter()}
    fails = {'role': [], 'form': []}
    for kept, mid, st, text in test_items:
        for ver in ('role', 'form'):
            ws = [x if ver == 'role' else wform.get(t['form'].lower(), 0) for t, x in kept]
            c = res[ver]
            c['n'] += 1
            cx = st in ('CX_AUX', 'CX_NOAUX')
            if cx:
                c['n_cx'] += 1
            if sum(ws) == 1:
                c['total_ok'] += 1
            if mid is None:
                c['no_main'] += 1
                continue
            c['n_main'] += 1
            s, fp = 0, None
            for (t, _), x in zip(kept, ws):
                s += x
                if s > 0:
                    fp = t['id']
                    break
            ok = fp == mid
            c['boundary_ok'] += ok
            if cx:
                c['n_cx_main'] += 1
                c['cx_boundary_ok'] += ok
            if not ok:
                fails[ver].append(text)
    print(f"test declaratives (Providence, Thomas; adult; >= 3 non-punct tokens): {res['role']['n']}")
    print(f"form weights estimated on train corpora: {len(wform)} forms with nonzero weight "
          f"(+1: {sum(1 for v in wform.values() if v == 1)}, -1: {sum(1 for v in wform.values() if v == -1)})")
    for ver in ('role', 'form'):
        c = res[ver]
        print(f"\n== W_{ver}")
        print(f"  sum == 1: {c['total_ok']}/{c['n']} = {c['total_ok']/c['n']:.3f}")
        print(f"  no finite main (excluded from boundary): {c['no_main']}")
        print(f"  first positive == main finite: {c['boundary_ok']}/{c['n_main']} = {c['boundary_ok']/c['n_main']:.3f}")
        print(f"  complex subjects: {c['cx_boundary_ok']}/{c['n_cx_main']} = {c['cx_boundary_ok']/max(1,c['n_cx_main']):.3f}")
    rng = random.Random(20261204)
    for ver in ('role', 'form'):
        print(f"\n-- 30 boundary failures, W_{ver}")
        for i, s in enumerate(rng.sample(fails[ver], 30)):
            print(f"   {i+1:2d}. {s}")
    print("\nform weights of selected forms:", {f: wform.get(f, 0) for f in ['that', 'is', "'s", 'are', 'was', 'saw', 'can', 'do', 'have', 'go', 'want', 'if', 'when', 'who', 'which', 'because']})


if __name__ == '__main__':
    main(sys.argv[1])
