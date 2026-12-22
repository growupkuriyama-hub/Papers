exec(open('rec.py').read())
import itertools, re
def inL2(w):
    m=re.fullmatch(r'(a*)([ce])(b*)',w)
    return bool(m) and len(m[1])==len(m[3]) and (m[2]=='e' or len(m[1])%2==0)
L2={'a'*n+x+'b'*n for n in range(7) for x in 'ce' if 2*n+1<=N and inL2('a'*n+x+'b'*n)}
def s_c(w): return frozenset(ch for ch in w if ch in 'ce')
words=sorted([w for w in L2 if len(w)<=9],key=lambda w:(len(w),w))
cost=lambda F: sum(len(w)+1 for w in F)
best=[]
for r in range(1,5):
    for F in itertools.combinations(words,r):
        if rec(set(F),s_c)==L2: best.append((cost(F),F))
best.sort(); print("min char:",best[:5])
print("rec{c,aacbb}",sorted(rec({'c','aacbb'},s_c),key=len)); print("rec{e,aeb}",sorted(rec({'e','aeb'},s_c),key=len))
print("CE trivial on {c,aacbb,e,aeb} subset of L?",rec({'c','aacbb','e','aeb'},s_triv)<=L2)
def learn(seq,s=s_c):
    H=set(); K=[]
    for w in seq:
        K.append(w)
        if w not in H: H=rec(set(K),s)
    return H
found=[]
for r in (4,5):
  for F in itertools.combinations_with_replacement(words[:7],r):
    if rec(set(F),s_c)!=L2: continue
    res={p:(learn(p)==L2) for p in set(itertools.permutations(F))}
    if len(set(res.values()))>1:
        found.append((cost(F),F,sorted([p for p,v in res.items() if not v])[:2],sorted([p for p,v in res.items() if v])[:2]))
found.sort(); print("order-dep:",found[:4])
