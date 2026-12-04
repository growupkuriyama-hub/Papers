"""Round 4 corpus measurement (researcher-side only; parses are NEVER given to any learner).

PRE-COMMITTED DEFINITIONS (committed before the first run; any later change is reported as
exploratory in 09_CORPUS_AUDIT.md).

Data: UD-CHILDES silver (xiulinyang, c313f5f), 11 files.  The files are NOT per child: several
files contain the same corpus (e.g. three files contain the whole Brown corpus).  Units:
  * utterance = one sent_id; duplicates across files are dropped (first occurrence kept);
    for each dropped duplicate we check that the text is identical and count mismatches.
  * corpus = metadata corpus_name (6 corpora).
  * session (cluster unit for the bootstrap) = (corpus_name, age of the most recent preceding
    Target_Child utterance in file order); utterances before any Target_Child utterance get
    session (corpus_name, 'NA').  This is an approximation: two children of one corpus recorded
    at the same age in months would be merged; the child identity is not in the metadata.
  * child age of an adult utterance = that same most-recent Target_Child speaker_age (months);
    it is an approximation of the age of the child being addressed.
Speakers: CHILD roles = Target_Child, Child, Sibling, Brother, Sister; all others ADULT.

Clause analysis re-uses Round 3 `analyse` (root R, subj(R), finite markers, Q_STRICT, polar).
Clause types (ADULT):
  POLAR = analyse q_strict and polar;  WHQ = q_strict and not polar;
  DECL  = analyse decl and text does not end with '?' and R has no expl child;
  EXIST = R has an expl child with lemma 'there', subj(R) follows the first finite marker,
          text does not end with '?'.
Subject type of subj(R) (S = subj token, sub = subtree(S)):
  PRON   : S.upos in {PRON, PROPN} and |sub| == 1, or S.upos == PRON
  SIMPLE : S.upos == NOUN and no child of S has deprel in MOD
  CX     : S has a child with deprel in MOD = {acl, acl:relcl, nmod} that FOLLOWS S
           (post-head modifier).  CX_AUX = CX and sub contains a UPOS AUX token other than S;
           CX_NOAUX = CX and not CX_AUX.
  OTHER  : everything else (e.g. NOUN with only pre-head modifiers counts as SIMPLE; clausal
           subjects, numerals, etc. are OTHER).
Agreement:
  head number n_h = Number feature of S (S.upos == NOUN);
  local noun = the linearly LAST token in sub with upos NOUN and Number feature, other than S,
  that precedes the agreeing verb; n_l = its Number.
  MM (mismatch) = n_h and n_l defined and n_h != n_l.
  agreeing verb V: POLAR/WHQ: the fronted marker A; DECL: the first finite marker of R after S,
  or R itself if R.upos == VERB and it has no marker; EXIST: first finite marker of R.
  number-distinctive(V) = form.lower() in DIST, or V.upos == VERB and xpos in {VBZ, VBP}.
  DIST = {is, are, 's, 're, was, were, has, have, does, do, doesn't, don't, isn't, aren't,
          wasn't, weren't, hasn't, haven't}.  ('s is ambiguous between is/has: both singular.)
  For the agreement cell of a clause we also require that V is number-distinctive.
Cells reported (ADULT; counts, then per-session cluster bootstrap 95% intervals for ratios):
  [A1] subject types by clause type (POLAR, WHQ, DECL);
  [A2] rho_aux   = (POLAR CX_AUX / POLAR all) / (DECL CX_AUX / DECL all)
       rho_noaux = (POLAR CX_NOAUX / POLAR all) / (DECL CX_NOAUX / DECL all)
       kappa     = rho_aux / rho_noaux   (indirect-negative-evidence test, see 08)
  [A3] agreement mismatch with distinctive verb: DECL_MM (diagnostic for head vs nearest),
       POLAR_MM, WHQ_MM, EXIST_MM (non-diagnostic for head vs nearest-preceding-noun);
       and how many of each have the verb agreeing with the head vs with the local noun
       (number of V from form: is/'s/was/has/does/VBZ = Sing; are/'re/were/have/do/VBP = Plur).
  [A4] Round 3 corrections: overlap gamma of (a) PRE_ADVCL_NOTAG and (b) comp-v7 in one question.
  [A5] age table: cumulative counts of the cells by approximate child age (12-month bins).
Manual audit samples (random.Random(20261204)): 40 each of POLAR CX_NOAUX, POLAR_MM, WHQ_MM,
DECL_MM, EXIST_MM, POLAR PRE_ADVCL_NOTAG; recall sample: 60 random adult POLAR clauses whose subject
type is SIMPLE/PRON/OTHER and that contain >= 6 tokens (checked by hand for missed CX subjects).
"""
import glob
import os
import random
import sys
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'round3-emergence', 'code'))
from data_audit import read_conllu, analyse, feats, CHILD_ROLES  # noqa: E402

MOD = {'acl', 'acl:relcl', 'nmod'}
DIST = {'is', 'are', "'s", "'re", 'was', 'were', 'has', 'have', 'does', 'do', "doesn't", "don't",
        "isn't", "aren't", "wasn't", "weren't", "hasn't", "haven't"}
SING = {'is', "'s", 'was', 'has', 'does', "doesn't", "isn't", "wasn't", "hasn't"}
PLUR = {'are', "'re", 'were', 'have', 'do', "don't", "aren't", "weren't", "haven't"}


def kids_of(toks):
    k = defaultdict(list)
    for t in toks:
        k[t['head']].append(t)
    return k


def subtree(kids, t):
    out, st = [], [t]
    while st:
        u = st.pop()
        out.append(u)
        st.extend(kids[u['id']])
    return out


def subj_type(kids, S):
    sub = subtree(kids, S)
    if S['upos'] == 'PRON' or (S['upos'] == 'PROPN' and len(sub) == 1):
        return 'PRON', sub
    if S['upos'] != 'NOUN':
        return 'OTHER', sub
    post = [c for c in kids[S['id']] if c['deprel'] in MOD and c['id'] > S['id']]
    if not post:
        return 'SIMPLE', sub
    if any(u['upos'] == 'AUX' and u['id'] != S['id'] for u in sub):
        return 'CX_AUX', sub
    return 'CX_NOAUX', sub


def vnum(V, xpos):
    f = V['form'].lower()
    if f in SING or xpos == 'VBZ':
        return 'Sing'
    if f in PLUR or xpos == 'VBP':
        return 'Plur'
    return None


def main(silver_dir):
    rng = random.Random(20261204)
    paths = sorted(glob.glob(os.path.join(silver_dir, '*.conllu')))
    seen = {}
    dup = 0
    dup_text_mismatch = 0
    cnt = Counter()
    sess_cnt = defaultdict(Counter)
    age_cnt = defaultdict(Counter)
    ex = defaultdict(list)
    recall_pool = []
    corpora = Counter()
    for p in paths:
        last_age = 'NA'
        xpos_cache = {}
        for meta, toks in read_conllu_x(p):
            sid = meta.get('sent_id')
            text = meta.get('text', ' '.join(t['form'] for t in toks))
            role = meta.get('speaker_role', '?')
            if role == 'Target_Child':
                try:
                    _a = float(meta.get('speaker_age'))
                    if _a == _a:          # bug fix after first run: skip 'nan' ages
                        last_age = round(_a, 2)
                except (TypeError, ValueError):
                    pass
            if sid in seen:
                dup += 1
                if seen[sid] != text:
                    dup_text_mismatch += 1
                continue
            seen[sid] = text
            if any(r in role for r in CHILD_ROLES):
                continue
            corp = meta.get('corpus_name', '?')
            corpora[corp] += 1
            sess = (corp, last_age)
            agebin = 'NA' if last_age == 'NA' else int(last_age // 12) * 12
            a = analyse(toks, text)
            cnt['adult_utt'] += 1
            if a is None or a.get('subj') is None or not a.get('markers'):
                continue
            kids = kids_of(toks)
            R = a['R']
            S = a['subj']
            has_expl = any(c['deprel'] == 'expl' and c['lemma'] == 'there' for c in kids[R['id']])
            ctype = None
            V = None
            if a.get('inv') and a.get('q_strict'):
                ctype = 'POLAR' if a['polar'] else 'WHQ'
                V = a['A']
            elif a.get('decl') and not text.rstrip().endswith('?') and not has_expl:
                ctype = 'DECL'
                after = [m for m in a['markers'] if m['id'] > S['id']]
                V = after[0] if after else None
            elif has_expl and not text.rstrip().endswith('?') and a['markers'] and S['id'] > a['markers'][0]['id']:
                ctype = 'EXIST'
                V = a['markers'][0]
            if ctype is None:
                continue
            if V is None and ctype == 'DECL' and R['upos'] == 'VERB':
                V = R
            st, sub = subj_type(kids, S)
            keyset = [f'{ctype}', f'{ctype}_{st}']
            # agreement
            mm = False
            if V is not None and S['upos'] == 'NOUN':
                nh = feats(S).get('Number')
                locs = [u for u in sub if u['upos'] == 'NOUN' and u['id'] != S['id'] and u['id'] < V['id']
                        and feats(u).get('Number')] if V['id'] > S['id'] else \
                       [u for u in sub if u['upos'] == 'NOUN' and u['id'] != S['id'] and feats(u).get('Number')]
                if nh and locs:
                    loc = max(locs, key=lambda u: u['id'])
                    nl = feats(loc).get('Number')
                    if nl != nh:
                        xp = V.get('xpos', '')
                        if V['form'].lower() in DIST or (V['upos'] == 'VERB' and xp in ('VBZ', 'VBP')):
                            mm = True
                            vn = vnum(V, xp)
                            keyset.append(f'{ctype}_MM')
                            keyset.append(f'{ctype}_MM_agree_{"head" if vn == nh else ("local" if vn == nl else "unk")}')
                    # v2 (EXPLORATORY, added after the first run showed that most v1 DECL_MM hits are
                    # pre-head compounds/possessives, where the noun nearest the verb IS the head):
                    # MM_POST = a mismatching noun AFTER the head (head-vs-nearest diagnostic configuration);
                    # MM_PRE  = only pre-head mismatching nouns (refutes 'agree with the first noun').
                    post = [u for u in locs if u['id'] > S['id']]
                    xp = V.get('xpos', '')
                    dist = V['form'].lower() in DIST or (V['upos'] == 'VERB' and xp in ('VBZ', 'VBP'))
                    if dist and post:
                        lp = max(post, key=lambda u: u['id'])
                        if feats(lp).get('Number') != nh:
                            vn = vnum(V, xp)
                            keyset.append(f'{ctype}_MMPOST')
                            keyset.append(f'{ctype}_MMPOST_agree_{"head" if vn == nh else ("local" if vn == feats(lp).get("Number") else "unk")}')
                    pre = [u for u in sub if u['upos'] == 'NOUN' and u['id'] < S['id'] and feats(u).get('Number') not in (None, nh)]
                    if dist and pre and not post:
                        vn = vnum(V, xp)
                        keyset.append(f'{ctype}_MMPRE')
                        keyset.append(f'{ctype}_MMPRE_agree_{"head" if vn == nh else "other"}')
            if ctype == 'POLAR':
                if a.get('pre_advcl_notag'):
                    keyset.append('POLAR_PRE_ADVCL_NOTAG')
                    if comp_v7(a, toks, kids):
                        keyset.append('POLAR_PRE_ADVCL_AND_COMP')
                if st == 'SIMPLE' or st == 'PRON':
                    if comp_v7(a, toks, kids):
                        keyset.append('POLAR_COMP_V7')
            if a.get('q_strict') and a.get('pre_advcl_notag'):
                keyset.append('Q_PRE_ADVCL_NOTAG')
                if comp_v7(a, toks, kids):
                    keyset.append('Q_PRE_ADVCL_AND_COMP')
            if a.get('q_strict') and st in ('SIMPLE', 'PRON') and comp_v7(a, toks, kids):
                keyset.append('Q_COMP_V7')
            for k in keyset:
                cnt[k] += 1
                sess_cnt[sess][k] += 1
                age_cnt[agebin][k] += 1
                ex[k].append(text)
            if ctype == 'POLAR' and st in ('SIMPLE', 'PRON', 'OTHER') and len(toks) >= 6:
                recall_pool.append(text)
    return dict(cnt=cnt, sess=sess_cnt, age=age_cnt, ex=ex, recall=recall_pool, dup=dup,
                dupmis=dup_text_mismatch, corpora=corpora, rng=rng)


def comp_v7(a, toks, kids):
    """Round 3 condition (b) v7: a clausal dependent of R after the fronted marker containing a finite AUX."""
    A, R = a.get('A'), a['R']
    if A is None:
        return False
    for c in kids[R['id']]:
        if c['deprel'] in ('ccomp', 'xcomp', 'advcl', 'obj', 'csubj') and c['id'] > A['id']:
            if any(u['upos'] == 'AUX' and u['id'] > A['id'] and feats(u).get('VerbForm') == 'Fin'
                   for u in subtree(kids, c)):
                return True
    return False


def read_conllu_x(path):
    """read_conllu plus xpos."""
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
                         'xpos': cols[4], 'feats': cols[5],
                         'head': int(cols[6]) if cols[6].isdigit() else -1, 'deprel': cols[7]})
    if toks:
        yield meta, toks


def ratio(c, num, den, num2, den2):
    a, b, x, y = c[num], c[den], c[num2], c[den2]
    if b == 0 or x == 0 or y == 0:
        return float('nan')
    return (a / b) / (x / y)


def boot(sess, f, B=2000, seed=20261204):
    rng = random.Random(seed)
    keys = list(sess)
    vals = []
    for _ in range(B):
        c = Counter()
        for _k in range(len(keys)):
            c.update(sess[keys[rng.randrange(len(keys))]])
        v = f(c)
        if v == v:
            vals.append(v)
    vals.sort()
    if not vals:
        return (float('nan'), float('nan'))
    return (vals[int(0.025 * len(vals))], vals[int(0.975 * len(vals)) - 1])


if __name__ == '__main__':
    r = main(sys.argv[1])
    c = r['cnt']
    print(f"dedup: dropped {r['dup']} duplicate sent_ids; text mismatches among duplicates: {r['dupmis']}")
    print("adult utterances by corpus:", dict(r['corpora']))
    print("adult utterances:", c['adult_utt'], " sessions:", len(r['sess']))
    print("\n[A1] subject types")
    for ct in ('POLAR', 'WHQ', 'DECL', 'EXIST'):
        row = {st: c[f'{ct}_{st}'] for st in ('PRON', 'SIMPLE', 'CX_NOAUX', 'CX_AUX', 'OTHER')}
        print(f"  {ct:6s} total {c[ct]:7d}  ", row)
    rho_aux = lambda cc: ratio(cc, 'POLAR_CX_AUX', 'POLAR', 'DECL_CX_AUX', 'DECL')
    rho_no = lambda cc: ratio(cc, 'POLAR_CX_NOAUX', 'POLAR', 'DECL_CX_NOAUX', 'DECL')
    kap = lambda cc: (rho_aux(cc) / rho_no(cc)) if rho_no(cc) == rho_no(cc) and rho_no(cc) > 0 else float('nan')
    print("\n[A2] rho_aux = %.4f  CI %s" % (rho_aux(c), boot(r['sess'], rho_aux)))
    print("     rho_noaux = %.4f  CI %s" % (rho_no(c), boot(r['sess'], rho_no)))
    print("     kappa = rho_aux/rho_noaux = %.4f  CI %s" % (kap(c), boot(r['sess'], kap)))
    exp_aux = c['POLAR'] * c['DECL_CX_AUX'] / max(1, c['DECL'])
    exp_aux_adj = exp_aux * rho_no(c)
    print("     expected POLAR CX_AUX if uniform with declaratives: %.1f; if scaled by rho_noaux: %.1f; observed (auto): %d"
          % (exp_aux, exp_aux_adj, c['POLAR_CX_AUX']))
    print("\n[A3] agreement mismatch with number-distinctive verb")
    for ct in ('DECL', 'POLAR', 'WHQ', 'EXIST'):
        print(f"  {ct:6s} MM {c[ct + '_MM']:5d}   agree head {c[ct + '_MM_agree_head']:5d}  local {c[ct + '_MM_agree_local']:4d}  unk {c[ct + '_MM_agree_unk']:4d}")
    print("\n[A3v2, exploratory] mismatching noun after the head (MMPOST) / only before the head (MMPRE)")
    for ct in ('DECL', 'POLAR', 'WHQ', 'EXIST'):
        print(f"  {ct:6s} MMPOST {c[ct + '_MMPOST']:5d} (head {c[ct + '_MMPOST_agree_head']}, local {c[ct + '_MMPOST_agree_local']}, unk {c[ct + '_MMPOST_agree_unk']})"
              f"   MMPRE {c[ct + '_MMPRE']:5d} (head {c[ct + '_MMPRE_agree_head']}, other {c[ct + '_MMPRE_agree_other']})")
    print("\n[A4] Round 3 corrections")
    print("  POLAR PRE_ADVCL_NOTAG:", c['POLAR_PRE_ADVCL_NOTAG'], " of which also comp-v7:", c['POLAR_PRE_ADVCL_AND_COMP'])
    print("  all-Q PRE_ADVCL_NOTAG:", c['Q_PRE_ADVCL_NOTAG'], " of which also comp-v7:", c['Q_PRE_ADVCL_AND_COMP'],
          " all-Q comp-v7 (simple/pron subj):", c['Q_COMP_V7'], " POLAR comp-v7 (simple/pron):", c['POLAR_COMP_V7'])
    print("\n[A5] cumulative counts by approximate child age (months, 12-month bins)")
    keys = ['POLAR', 'DECL', 'POLAR_CX_NOAUX', 'POLAR_CX_AUX', 'DECL_CX_AUX', 'DECL_MMPOST', 'POLAR_MMPOST', 'WHQ_MMPOST', 'EXIST_MMPOST',
            'POLAR_PRE_ADVCL_NOTAG', 'POLAR_COMP_V7']
    cum = Counter()
    bins = sorted([b for b in r['age'] if b != 'NA']) + (['NA'] if 'NA' in r['age'] else [])
    print("  bin  " + " ".join(f"{k[:14]:>14s}" for k in keys))
    for b in bins:
        cum.update(r['age'][b])
        print(f"  <{b if b == 'NA' else b + 12:>4}" + " ".join(f"{cum[k]:14d}" for k in keys))
    print("\n== manual audit samples (seed 20261204)")
    rng = random.Random(20261204)
    for k in ('POLAR_CX_NOAUX', 'POLAR_CX_AUX', 'DECL_CX_AUX', 'POLAR_MMPOST', 'WHQ_MMPOST', 'DECL_MMPOST', 'EXIST_MMPOST', 'DECL_MMPRE', 'POLAR_PRE_ADVCL_NOTAG'):
        xs = r['ex'][k]
        print(f"-- {k} (n={len(xs)})")
        for i, s in enumerate(rng.sample(xs, min(40, len(xs)))):
            print(f"   {i + 1:2d}. {s}")
    print(f"-- RECALL pool POLAR non-CX >=6 tokens (n={len(r['recall'])})")
    for i, s in enumerate(rng.sample(r['recall'], 60)):
        print(f"   {i + 1:2d}. {s}")
