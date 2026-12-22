exec(open('s4.py').read().split("F=('c'")[0].replace('for r in range(1,7)','for r in range(0)'))
found=[]
W=words[:8]
for r in (5,6):
  for F in itertools.combinations(W,r):
    if rec(set(F),s_p)!=L2: continue
    res={p:(learn(p,s_p)==L2) for p in itertools.permutations(F)}
    if len(set(res.values()))>1:
        bad=[p for p,v in res.items() if not v]; good=[p for p,v in res.items() if v]
        found.append((cost(F),F,min(bad,key=str),min(good,key=str))); 
found.sort()
for x in found[:3]: print(x)
print(len(found))
