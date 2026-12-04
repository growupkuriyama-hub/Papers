"""Tag questions whose host clause has a subject containing an auxiliary (v5, post-hoc).
TAG = ADULT utterance ending in '?', last non-punct tokens are [AUX (PART)? PRON] (e.g. "isn't it"),
and the host clause (root R) has subj before all finite markers, with an AUX inside an
acl:relcl/acl/csubj-like subtree within the subject (DECL_CX_STRICT-type subject).
De-duplicated by sent_id.  All hits are printed for manual audit."""
import glob, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from data_audit import read_conllu, CHILD_ROLES
from collections import defaultdict
seen=set(); hits=[]; ntag=0
for p in sorted(glob.glob(os.path.join(sys.argv[1], '*.conllu'))):
    for meta, toks in read_conllu(p):
        sid=meta.get('sent_id')
        if sid in seen: continue
        seen.add(sid)
        role=meta.get('speaker_role','?')
        if any(r in role for r in CHILD_ROLES): continue
        text=meta.get('text','')
        if not text.endswith('?'): continue
        nonp=[t for t in toks if t['upos']!='PUNCT']
        if len(nonp)<4: continue
        tail=nonp[-3:] if nonp[-2]['upos']=='PART' else nonp[-2:]
        if not (tail[0]['upos']=='AUX' and tail[-1]['upos']=='PRON'): continue
        ntag+=1
        kids=defaultdict(list)
        for t in toks: kids[t['head']].append(t)
        def sub(t):
            out=[];st=[t]
            while st:
                u=st.pop();out.append(u);st.extend(kids[u['id']])
            return out
        tail_ids={t['id'] for t in tail}
        for t in toks:
            if t['deprel'] in ('nsubj','nsubj:pass','csubj') and t['id'] not in tail_ids and t['id']<tail[0]['id']:
                st=sub(t)
                rels=[u for u in st if u['deprel'] in ('acl:relcl','acl','csubj') or u is t and t['deprel']=='csubj']
                if any(any(v['upos']=='AUX' for v in sub(r)) for r in rels):
                    hits.append(text); break
print("adult tag questions (dedup):", ntag, " with aux-containing subject (parser):", len(hits))
for h in hits: print("   ", h)
