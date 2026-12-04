"""Condition (b) frequency (v6 and v7, post-hoc): ADULT inverted questions (Q_STRICT as in data_audit)
whose root has a ccomp/xcomp/advcl/obj-with-clause dependent AFTER the fronted auxiliary whose
subtree contains a UPOS AUX token (an auxiliary later than the fronted one inside a clausal
complement), and whose subject has no AUX.  De-duplicated by sent_id.  30 random examples printed."""
import glob, os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from data_audit import read_conllu, analyse, CHILD_ROLES, feats
from collections import defaultdict
seen=set(); n_q=0; hits=[]; hits_polar=0; fin=[]; fin_polar=[]
for p in sorted(glob.glob(os.path.join(sys.argv[1], '*.conllu'))):
    for meta, toks in read_conllu(p):
        sid=meta.get('sent_id')
        if sid in seen: continue
        seen.add(sid)
        if any(r in meta.get('speaker_role','?') for r in CHILD_ROLES): continue
        text=meta.get('text','')
        a=analyse(toks, text)
        if not a or not a.get('q_strict'): continue
        n_q+=1
        if a['cx_aux']: continue
        A=a['A']; R=a['R']
        kids=defaultdict(list)
        for t in toks: kids[t['head']].append(t)
        def sub(t):
            out=[];st=[t]
            while st:
                u=st.pop();out.append(u);st.extend(kids[u['id']])
            return out
        ok=False; okf=False
        for c in kids[R['id']]:
            if c['deprel'] in ('ccomp','xcomp','advcl','obj','csubj') and c['id']>A['id']:
                if any(u['upos']=='AUX' and u['id']>A['id'] for u in sub(c)):
                    ok=True
                if any(u['upos']=='AUX' and u['id']>A['id'] and feats(u).get('VerbForm')=='Fin' for u in sub(c)):
                    okf=True
        if ok:
            hits.append(text); hits_polar+=a['polar']
        if okf:
            fin.append(text)
            if a['polar']: fin_polar.append(text)
print("adult strict inverted questions:", n_q, " with an AUX inside a later clausal dependent (simple subject):", len(hits), " polar:", hits_polar)
for t in random.Random(20261204).sample(hits, 30): print("   ", t)
# v7 (post-hoc, after the v6 manual audit found non-finite be/being false positives): finite AUX only
print("v7 finite-AUX only:", len(fin), " polar:", len(fin_polar))
for t in random.Random(20261205).sample(fin_polar, 40): print("   ", t)
