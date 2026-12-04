"""Data audit on UD-English-CHILDES (silver; gold for cross-check).  Researcher-side counts only.

Definitions are FIXED here before running (internal pre-commitment, not an external registration).
Input: CoNLL-U files with comment metadata (speaker_role, type, child_name, corpus_name).
  Multi-word token lines (ids with '-') and empty nodes are skipped.
Speaker groups: CHILD = speaker_role contains Target_Child, Child, Sibling, Brother, Sister;
  ADULT = all other roles (Mother, Father, Investigator, Grandmother, Adult, ...).
Root clause R = token with head 0.  subj(R) = first child of R with deprel nsubj or nsubj:pass.
finite markers of R = children of R with deprel aux, aux:pass or cop and UPOS AUX;
  if R itself has UPOS AUX (e.g. elliptical 'can you?') it counts as a marker.
INV (subject-aux inverted clause): subj(R) exists and some finite marker A of R precedes subj(R);
  A* = the leftmost such marker (the fronted auxiliary).
POLAR = INV and no wh-word (lemma in WH) occurs before A*.   WHQ = INV and not POLAR.
DECL = subj(R) exists, every finite marker of R follows subj(R), and at least one marker exists,
  and the text does not end in '?'.
subtree(t) = t and all its descendants.
CX_AUX(subject)  = subtree(subj) \\ {subj} contains a token with UPOS AUX   (aux inside the subject)
CX_REL(subject)  = subtree(subj) contains a token with deprel acl:relcl or acl
DECISIVE_POLAR   = POLAR and CX_AUX(subj)          (Legate & Yang / Pullum & Scholz type)
PRE_AUX_Q        = INV and some UPOS AUX token precedes A*  (the first auxiliary of the
                   utterance is not the fronted one; evidence against 'front the first Aux'
                   that does not involve a complex subject)
PRE_AUX_Q_SIMPLE = PRE_AUX_Q and not CX_AUX(subj)
DECL_CX_AUX      = DECL and CX_AUX(subj)
REL position counts in DECL (any NP with an acl:relcl/acl dependent):
   SUBJ  (in subtree of subj(R)),  OBJ (child obj of R and its subtree),
   PRED  (R is NOUN/PROPN/PRON with a cop child, relcl attached to R),
   OTHER (anything else, e.g. obl, nmod, iobj)
AGR_ENV = DECL whose subj(R) head is NOUN with Number feature n, and subtree(subj) contains another
   NOUN with Number != n  (agreement-attraction environment; a grammatical environment, not an error)
Rates are reported with Wilson 95% intervals; utterances are treated as units (no
speaker/session clustering correction; see 03_DATA_AUDIT.md for this limitation).
--- v2 (added AFTER seeing v1 output; recorded as a post-hoc revision) ---
v1 categories were dominated by locative inversion ('Here's one that you'd like'), tag questions
('It was outside, wasn't it?') and disfluent repetitions.  Strict categories:
Q_STRICT      = INV, text ends with '?', and no token before A* has lemma 'here' or 'there'
DECISIVE_STRICT = Q_STRICT and POLAR and some AUX inside subtree(subj) lies inside an acl:relcl/acl
                  subtree that is itself inside subtree(subj)
PRE_ADVCL_Q   = Q_STRICT and some child of R with deprel advcl has its whole subtree before A* and
                that subtree contains a UPOS AUX token (fronted adverbial clause with an auxiliary)
DECL_CX_STRICT = DECL, no expl child of R, and some AUX inside an acl:relcl/acl subtree within subj
PRE_ADVCL_NOTAG = PRE_ADVCL_Q and the subject is not the last non-punctuation token and the
                advcl does not begin with 'because' (removes '…, aren't you?' tags; v3, post-hoc)
v4 (post-hoc): utterances are de-duplicated globally by sent_id (the same adult utterance
  appears in several child files, e.g. Weist Emma/Roman, Brown Eve/Sarah files).
All examples of DECISIVE_STRICT and DECL_CX_STRICT (adult) are printed for full manual audit;
PRE_ADVCL_Q is audited on a random sample of 40.
For manual audit, up to 12 examples per category are printed (random.Random(20261204)).
"""
import glob
import math
import os
import random
import sys
from collections import Counter, defaultdict

WH = {'what', 'who', 'whom', 'whose', 'which', 'where', 'when', 'why', 'how'}
CHILD_ROLES = ('Target_Child', 'Child', 'Sibling', 'Brother', 'Sister')


def read_conllu(path):
    meta, toks = {}, []
    with open(path, encoding='utf-8') as f:
        for line in f:
            line = line.rstrip('\n')
            if not line:
                if toks:
                    yield meta, toks
                meta, toks = {}, []
                continue
            if line.startswith('#'):
                if ' = ' in line:
                    k, v = line[1:].split(' = ', 1)
                    meta[k.strip()] = v.strip()
                continue
            cols = line.split('\t')
            if '-' in cols[0] or '.' in cols[0]:
                continue
            toks.append({'id': int(cols[0]), 'form': cols[1], 'lemma': cols[2].lower(), 'upos': cols[3],
                         'feats': cols[5], 'head': int(cols[6]) if cols[6].isdigit() else -1,
                         'deprel': cols[7]})
    if toks:
        yield meta, toks


def feats(t):
    d = {}
    if t['feats'] != '_':
        for kv in t['feats'].split('|'):
            if '=' in kv:
                k, v = kv.split('=', 1)
                d[k] = v
    return d


def analyse(toks, text=''):
    byid = {t['id']: t for t in toks}
    kids = defaultdict(list)
    for t in toks:
        kids[t['head']].append(t)
    roots = [t for t in toks if t['head'] == 0]
    if not roots:
        return None
    R = roots[0]

    def subtree(t):
        out, st = [], [t]
        while st:
            u = st.pop()
            out.append(u)
            st.extend(kids[u['id']])
        return out
    subj = next((c for c in sorted(kids[R['id']], key=lambda x: x['id'])
                 if c['deprel'] in ('nsubj', 'nsubj:pass')), None)
    markers = [c for c in kids[R['id']] if c['deprel'] in ('aux', 'aux:pass', 'cop') and c['upos'] == 'AUX']
    if R['upos'] == 'AUX':
        markers.append(R)
    markers.sort(key=lambda x: x['id'])
    res = {'R': R, 'subj': subj, 'markers': markers}
    if subj is None or not markers:
        return res
    st = subtree(subj)
    st_ids = {u['id'] for u in st}
    res['cx_aux'] = any(u['upos'] == 'AUX' and u['id'] != subj['id'] for u in st)
    res['cx_rel'] = any(u['deprel'] in ('acl:relcl', 'acl') for u in st)
    pre = [m for m in markers if m['id'] < subj['id']]
    if pre:
        A = pre[0]
        res['inv'] = True
        res['A'] = A
        res['polar'] = not any(t['lemma'] in WH and t['id'] < A['id'] for t in toks)
        res['pre_aux'] = any(t['upos'] == 'AUX' and t['id'] < A['id'] for t in toks)
        strict = text.rstrip().endswith('?') and not any(t['lemma'] in ('here', 'there') and t['id'] < A['id'] for t in toks)
        res['q_strict'] = strict
        rels = [u for u in st if u['deprel'] in ('acl:relcl', 'acl')]
        rel_aux = any(any(v['upos'] == 'AUX' for v in subtree(r)) for r in rels)
        res['decisive_strict'] = strict and res['polar'] and rel_aux
        adv = False
        for c in kids[R['id']]:
            if c['deprel'] == 'advcl':
                sub = subtree(c)
                if max(u['id'] for u in sub) < A['id'] and any(u['upos'] == 'AUX' for u in sub):
                    adv = True
        res['pre_advcl'] = strict and adv
        nonp = [t for t in toks if t['upos'] != 'PUNCT']
        is_tag = bool(nonp) and nonp[-1]['id'] == subj['id']
        bec = any(c['deprel'] == 'advcl' and any(u['lemma'] == 'because' for u in subtree(c)) for c in kids[R['id']])
        res['pre_advcl_notag'] = res['pre_advcl'] and not is_tag and not bec
    elif all(m['id'] > subj['id'] for m in markers):
        res['decl'] = True
        rel_pos = []
        for t in toks:
            if t['deprel'] in ('acl:relcl', 'acl'):
                h = byid.get(t['head'])
                if h is None:
                    continue
                if h['id'] in st_ids:
                    rel_pos.append('SUBJ')
                elif h is R and any(c['deprel'] == 'cop' for c in kids[R['id']]):
                    rel_pos.append('PRED')
                else:
                    # is h inside an obj subtree of R?
                    objs = [c for c in kids[R['id']] if c['deprel'] == 'obj']
                    inobj = any(h['id'] in {u['id'] for u in subtree(o)} for o in objs)
                    rel_pos.append('OBJ' if inobj else 'OTHER')
        res['rel_pos'] = rel_pos
        rels = [u for u in st if u['deprel'] in ('acl:relcl', 'acl')]
        res['decl_cx_strict'] = (not any(c['deprel'] == 'expl' for c in kids[R['id']])) and \
            any(any(v['upos'] == 'AUX' for v in subtree(r)) for r in rels)
        if subj['upos'] == 'NOUN':
            n = feats(subj).get('Number')
            if n:
                res['agr_env'] = any(u['upos'] == 'NOUN' and u['id'] != subj['id'] and
                                     feats(u).get('Number') not in (None, n) for u in st)
    return res


def wilson(k, n):
    if n == 0:
        return (float('nan'), float('nan'))
    z = 1.96
    p = k / n
    d = 1 + z * z / n
    c = p + z * z / (2 * n)
    r = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    return ((c - r) / d, (c + r) / d)


def main(paths, label):
    rng = random.Random(20261204)
    C = defaultdict(Counter)        # group -> counter
    per_child = defaultdict(Counter)
    ex = defaultdict(list)
    roles = Counter()
    seen = set()
    dup = 0
    for p in paths:
        for meta, toks in read_conllu(p):
            sid = meta.get('sent_id')
            if sid is not None:
                if sid in seen:
                    dup += 1
                    continue
                seen.add(sid)
            role = meta.get('speaker_role', '?')
            roles[role] += 1
            g = 'CHILD' if any(r in role for r in CHILD_ROLES) else 'ADULT'
            text = meta.get('text', ' '.join(t['form'] for t in toks))
            a = analyse(toks, text)
            C[g]['utt'] += 1
            child = meta.get('child_name') or os.path.basename(p).split('_')[0]
            if g == 'ADULT':
                per_child[child]['utt'] += 1
            if a is None:
                continue
            if a.get('inv'):
                C[g]['INV'] += 1
                kinds = ['INV']
                if a['polar']:
                    C[g]['POLAR'] += 1
                    kinds.append('POLAR')
                    if a['cx_aux']:
                        C[g]['DECISIVE_POLAR'] += 1
                        kinds.append('DECISIVE_POLAR')
                    if a['cx_rel']:
                        C[g]['POLAR_CX_REL'] += 1
                if a['pre_aux']:
                    C[g]['PRE_AUX_Q'] += 1
                    kinds.append('PRE_AUX_Q')
                    if not a['cx_aux']:
                        C[g]['PRE_AUX_Q_SIMPLE'] += 1
                        kinds.append('PRE_AUX_Q_SIMPLE')
                if a['cx_aux']:
                    C[g]['INV_CX_AUX'] += 1
                    kinds.append('INV_CX_AUX')
                if a.get('q_strict'):
                    C[g]['Q_STRICT'] += 1
                    kinds.append('Q_STRICT')
                    if a['polar']:
                        C[g]['POLAR_STRICT'] += 1
                        kinds.append('POLAR_STRICT')
                if a.get('decisive_strict'):
                    C[g]['DECISIVE_STRICT'] += 1
                    kinds.append('DECISIVE_STRICT')
                if a.get('pre_advcl'):
                    C[g]['PRE_ADVCL_Q'] += 1
                    kinds.append('PRE_ADVCL_Q')
                if a.get('pre_advcl_notag'):
                    C[g]['PRE_ADVCL_NOTAG'] += 1
                    kinds.append('PRE_ADVCL_NOTAG')
                    if a['polar']:
                        C[g]['PRE_ADVCL_NOTAG_POLAR'] += 1
                for k in kinds:
                    if g == 'ADULT':
                        per_child[child][k] += 1
                        if k in ('DECISIVE_POLAR', 'PRE_AUX_Q_SIMPLE', 'INV_CX_AUX', 'DECISIVE_STRICT', 'PRE_ADVCL_Q', 'PRE_ADVCL_NOTAG'):
                            ex[k].append(text)
            elif a.get('decl'):
                C[g]['DECL'] += 1
                if a['cx_aux']:
                    C[g]['DECL_CX_AUX'] += 1
                    if g == 'ADULT':
                        ex['DECL_CX_AUX'].append(text)
                if a['cx_rel']:
                    C[g]['DECL_CX_REL'] += 1
                if a.get('decl_cx_strict'):
                    C[g]['DECL_CX_STRICT'] += 1
                    if g == 'ADULT':
                        ex['DECL_CX_STRICT'].append(text)
                        per_child[child]['DECL_CX_STRICT'] += 1
                for pos in a['rel_pos']:
                    C[g]['REL_' + pos] += 1
                if a.get('agr_env'):
                    C[g]['AGR_ENV'] += 1
                    if g == 'ADULT':
                        ex['AGR_ENV'].append(text)
                if g == 'ADULT':
                    per_child[child]['DECL'] += 1
                    if a['cx_aux']:
                        per_child[child]['DECL_CX_AUX'] += 1
    print(f"##### {label}  (duplicates removed by sent_id: {dup})")
    print("speaker roles (top 15):", roles.most_common(15))
    for g in ('ADULT', 'CHILD'):
        c = C[g]
        print(f"\n== {g}: utterances {c['utt']}")
        for k in ['INV', 'POLAR', 'DECISIVE_POLAR', 'POLAR_CX_REL', 'INV_CX_AUX', 'PRE_AUX_Q', 'PRE_AUX_Q_SIMPLE',
                  'Q_STRICT', 'POLAR_STRICT', 'DECISIVE_STRICT', 'PRE_ADVCL_Q', 'PRE_ADVCL_NOTAG', 'PRE_ADVCL_NOTAG_POLAR',
                  'DECL', 'DECL_CX_AUX', 'DECL_CX_STRICT', 'DECL_CX_REL', 'REL_SUBJ', 'REL_OBJ', 'REL_PRED', 'REL_OTHER', 'AGR_ENV']:
            den = {'POLAR': 'INV', 'DECISIVE_POLAR': 'POLAR', 'POLAR_CX_REL': 'POLAR', 'INV_CX_AUX': 'INV',
                   'PRE_AUX_Q': 'INV', 'PRE_AUX_Q_SIMPLE': 'INV', 'DECL_CX_AUX': 'DECL', 'DECL_CX_REL': 'DECL',
                   'AGR_ENV': 'DECL', 'POLAR_STRICT': 'Q_STRICT', 'DECISIVE_STRICT': 'POLAR_STRICT',
                   'PRE_ADVCL_Q': 'Q_STRICT', 'PRE_ADVCL_NOTAG': 'Q_STRICT', 'PRE_ADVCL_NOTAG_POLAR': 'POLAR_STRICT',
                   'DECL_CX_STRICT': 'DECL'}.get(k)
            if den:
                lo, hi = wilson(c[k], c[den])
                print(f"  {k:18s} {c[k]:8d} / {den} {c[den]:8d} = {c[k] / max(1, c[den]):.5f}  [{lo:.5f}, {hi:.5f}]")
            else:
                print(f"  {k:18s} {c[k]:8d}")
    print("\n== ADULT per corpus file: utt, POLAR_STRICT, DECISIVE_STRICT, PRE_ADVCL_Q, DECL, DECL_CX_STRICT")
    for ch, c in sorted(per_child.items()):
        print(f"  {ch:8s} {c['utt']:8d} {c['POLAR_STRICT']:7d} {c['DECISIVE_STRICT']:5d} {c['PRE_ADVCL_Q']:5d} "
              f"{c['DECL']:7d} {c['DECL_CX_STRICT']:6d}")
    print("\n== examples for manual audit (ADULT)")
    for k in ['DECISIVE_STRICT', 'PRE_ADVCL_Q', 'PRE_ADVCL_NOTAG', 'DECL_CX_STRICT', 'DECISIVE_POLAR', 'INV_CX_AUX', 'PRE_AUX_Q_SIMPLE', 'AGR_ENV']:
        xs = ex[k]
        lim = {'DECISIVE_STRICT': 10 ** 6, 'DECL_CX_STRICT': 40, 'PRE_ADVCL_Q': 40, 'PRE_ADVCL_NOTAG': 40}.get(k, 12)
        sample = rng.sample(xs, min(lim, len(xs)))
        print(f"-- {k} (n={len(xs)})")
        for s in sample:
            print("   ", s)


if __name__ == '__main__':
    base = sys.argv[1]
    which = sys.argv[2] if len(sys.argv) > 2 else 'silver'
    if which == 'silver':
        paths = sorted(glob.glob(os.path.join(base, '*.conllu')))
    else:
        paths = sorted(glob.glob(os.path.join(base, 'en_childes-ud-*.conllu')))
    main(paths, f"{which}: {len(paths)} files")
