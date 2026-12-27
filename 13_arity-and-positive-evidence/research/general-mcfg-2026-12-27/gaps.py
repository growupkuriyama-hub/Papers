# m: lower comp i -> upper comp m[i]. Target comps in lower comps loc (weakly increasing); D: gaps of upper context holding chosen letters
import itertools
for f in (2,3,4):
  A=[0,0];B=[0,0]
  for m in itertools.combinations_with_replacement(range(f),f):
    for k in range(2,f+1):
      for loc in itertools.combinations_with_replacement(range(f),k):
        for r in range(f):
          for D in itertools.combinations(range(f-1),r):
            up=lambda j:any(m[loc[j]]<=c<m[loc[j+1]] for c in D)       # target gap j filled from above upper node
            for r2 in range(f):
              for W in itertools.combinations(range(f-1),r2):          # gaps of lower node also filled between the nodes
                low_own={c for c in range(f-1) if c in W or any(m[c]<=d<m[c+1] for d in D)}
                low=lambda j:any(loc[j]<=c<loc[j+1] for c in low_own)
                after=lambda j:any(loc[j]<=c<loc[j+1] for c in D)
                J=range(k-1)
                ok=all(after(j) for j in J if low(j))
                if [up(j) for j in J]==[low(j) for j in J]: A[0]+=1;A[1]+=not ok
                if low_own==set(D): B[0]+=1;B[1]+=not ok
  print('f',f,'target-gap record: cases,failures',A,'| own-gap record:',B)
