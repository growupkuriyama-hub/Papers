from itertools import combinations,permutations,product
from functools import lru_cache
@lru_cache(None)
def features(w):
 n=len(w)
 return ({w[i:j] for i in range(n+1) for j in range(i,n+1)},
         {(w[:i],w[j:]) for i in range(n+1) for j in range(i,n+1)},
         {(w[i:j],w[k:l]) for i in range(n+1) for j in range(i,n+1) for k in range(j,n+1) for l in range(k,n+1)})
def make(L, probes=None):
 @lru_cache(None)
 def hyp(S,D):
  q={}; f=set(); uv=set()
  for w in frozenset(S):
   _,cx,b=features(w);uv.update(b)
   for c,e in cx:
    q[c,e]={v[len(c):len(v)-len(e)] for v in L if len(v)>=len(c)+len(e) and v.startswith(c) and v.endswith(e)}
  for w in D:f.update(features(w)[0])
  init={c for c in q if q[c]&f<=L}
  base={c:{w for w in q[c] if any(w in features(v)[0] for v in S)} for c in q}
  inv={c:[] for c in q}
  for a in q:
   for c in q:
    t=q[c]&f
    for u,v in uv:
     if all(u+w+v in q[a] for w in t):inv[c].append((a,u,v))
  yes=set()
  for w in (L if probes is None else probes):
   factors=features(w)[0]
   seen={(c,z) for c in q for z in base[c]&factors};todo=list(seen)
   while todo:
    c,z=todo.pop()
    for a,u,v in inv[c]:
     y=u+z+v
     if y in factors and (a,y) not in seen:seen.add((a,y));todo.append((a,y))
   if any((c,w) in seen for c in init):yes.add(w)
  return yes
 return hyp
def run(L):
 hyp=make(L)
 for seq in permutations(L):
  S=D=frozenset();yes=set();hist=[]
  for w in seq:
   D=D|{w}
   reset=not D<=yes
   if reset:S=D
   yes=hyp(S,D);hist.append((w, reset, sorted(yes)))
   if not D<=yes:return hist, D==L

def pooltrace(L, seq, probes):
 hyp=make(frozenset(L),frozenset(probes)|frozenset(seq))
 S=D=frozenset();yes=set();hist=[]
 for w in seq:
  D=D|{w}
  reset=not D<=yes
  if reset:S=D
  yes=hyp(S,D);hist.append((w,reset,bool(D<=yes),tuple(x for x in sorted(probes) if x in yes)))
 return hist

def family(n):
 def strings(a,k):return map(''.join,product(a,repeat=k))
 def mirror(x):return x[::-1].translate(str.maketrans('01','23'))
 out=set()
 for x in strings('01',n):
  y=mirror(x);a=x+'#'+y;p=x+'#'+y[0]+'h'+y[1:];b=y[0]+'h'+y[1:]
  out.update({'d'+a,'u'+a,'p'+p})
  for k in range(1,n+1):
   tail='h'*k+'e';out.update({'d'+p+tail,b+tail})
 assert len(out)==(2*n+3)*2**n and max(map(len,out))==3*n+4
 return out,mirror

if __name__=='__main__':
 for n in [2,3]:
  L,mirror=family(n);seen=0
  for x in map(''.join,product('01',repeat=n)):
   y=mirror(x); p=x+'#'+y[0]+'h'+y[1:]; a='d'+p+'h'*n+'e'
   tr=pooltrace(L,['p'+p,a,a,'u'+x+'#'+y],{y})
   assert y not in L and tr[1][1] and tr[1][3]==(y,) and tr[2][3]==(y,)
   seen+=1
   if seen==1:print(n, tr,flush=True)
  print(f'n={n}: all {seen} activation/retention checks passed',flush=True)
