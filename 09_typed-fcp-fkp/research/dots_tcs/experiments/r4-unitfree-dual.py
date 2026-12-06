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
  init={c for c in q if c==('','')}
  base={c:{w for w in q[c] if any(w in features(v)[0] for v in S)} for c in q}
  inv={c:[] for c in q}
  for a in q:
   for c in q:
    t=q[c]&f
    for u,v in uv:
     if not u and not v: continue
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
 A=lambda i: [x+'#'+mirror(x) for x in strings('01',i)]
 B=lambda i: [x+'#z' for x in strings('01',i)]
 out={'z','d','e'}|{'a'+v for v in A(n)+B(n)}
 for i in range(n+1):
  out.update('u'+'h'*i+'$'+w for w in A(i))
  out.update('v'+'h'*i+'$'+w for w in B(i))
 for i in range(n):out.update('w'+'h'*i+'$'+w for w in strings('23',i))
 out.update('g'+x[0]+'h'+x[1:] for x in strings('23',n))
 assert len(out)==8*2**n and max(map(len,out))==3*n+3
 return out,mirror


if __name__=='__main__':
 L,mirror=family(2); L.update({'tz','t00','t01','t10','t11'})
 count=0
 for x in map(''.join,product('01',repeat=2)):
  y=mirror(x)
  seq=['tz','a'+x+'#z','g'+y[0]+'h'+y[1:],'d','d']
  assert set(seq) <= L
  tr=pooltrace(L,seq,{'t'+y})
  assert 't'+y not in L and tr[3][1] and tr[3][3]==('t'+y,) and tr[4][3]==('t'+y,)
  print(x,tr,flush=True);count+=1
 print(count,'rank-one fixed-start unit-free activation and persistence probes passed')
