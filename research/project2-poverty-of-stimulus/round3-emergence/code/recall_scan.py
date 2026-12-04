"""Recall check for decisive polar questions, independent of the parser's subject attachment.
Candidates: ADULT utterances ending in '?', whose first token (after up to two discourse words
from DISC) is an auxiliary, containing a relativizer (who/that/which) or a bare-relative pattern
'N you/we/he/she/they/I AUX' later followed by another auxiliary.  All candidates are written to
recall_candidates.txt; a seeded random sample of 60 is printed for manual audit."""
import glob, os, random, re, sys
AUX = set("is are was were am can could will would shall should do does did has have had may might must isn't aren't wasn't weren't can't couldn't won't wouldn't shouldn't don't doesn't didn't hasn't haven't hadn't".split())
DISC = set("and but so oh well now then um uh look okay ok".split())
INNER = re.compile(r"\b(who|that|which)\b.*?\b(is|are|was|were|'s|'re|'ve|'d|'ll|can|could|will|would|should|do|does|did|has|have|had)\b")
CHILD = ('Target_Child', 'Child', 'Sibling', 'Brother', 'Sister')
cands = []
for p in sorted(glob.glob(os.path.join(sys.argv[1], '*.conllu'))):
    role = text = None
    for line in open(p, encoding='utf-8'):
        if line.startswith('# speaker_role = '):
            role = line.split(' = ', 1)[1].strip()
        elif line.startswith('# text = '):
            text = line.split(' = ', 1)[1].strip()
            if role and not any(c in role for c in CHILD) and text.endswith('?'):
                w = re.findall(r"[a-z']+", text.lower())
                i = 0
                while i < 2 and i < len(w) and w[i] in DISC:
                    i += 1
                if i < len(w) and w[i] in AUX and INNER.search(' '.join(w[i + 1:])):
                    cands.append((os.path.basename(p).split('_')[0], text))
open('recall_candidates.txt', 'w').write('\n'.join(f"{c}\t{t}" for c, t in cands))
print(len(cands), "candidates")
for c, t in random.Random(20261204).sample(cands, min(60, len(cands))):
    print(c, '|', t)
