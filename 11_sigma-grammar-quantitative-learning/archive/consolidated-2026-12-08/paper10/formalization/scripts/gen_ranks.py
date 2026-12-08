"""Export the ranked and layered buckets of the labelled three-element corpus."""
from pathlib import Path
from export_lower import B
import gzip
import itertools
import json
import sys

pairs=list(itertools.product(B, repeat=2))

def valid(f,r,x,y,J):
    z=f[3*x+y]
    if any(f[3*u+v]!=z for u,v in pairs if (J&1 or u==x) and (J&2 or v==y)):
        return False
    return (J&1 or r[x]<=r[z]) and (J&2 or r[y]<=r[z])

def cap_array(f,r,k):
    D=set(f)
    allowed={(x,y):[J for J in range(4) if valid(f,r,x,y,J)] for x,y in pairs}
    cur={(p,1<<q):1 for p,q in itertools.product(D,repeat=2) if p!=q and r[p]==k}
    while True:
        nxt=cur.copy()
        states=[(p,S,w) for (p,S),w in cur.items()]+[(p,0,0) for p in B]
        for (x,L,a),(y,R,b) in itertools.product(states,repeat=2):
            if a+b==0:
                continue
            p=f[3*x+y]
            used=int(a>0)+2*int(b>0)
            if r[p]!=k or all(J&used for J in allowed[x,y]):
                continue
            S=0
            for u,v in pairs:
                if ((L>>u)&1 and (v==y or (R>>v)&1)) or ((R>>v)&1 and u==x):
                    S |= 1<<f[3*u+v]
            if not ((S>>p)&1):
                nxt[p,S]=max(nxt.get((p,S),0),min(4,a+b))
        if nxt==cur:
            assert max(cur.values(),default=0)<4
            return sum(j*4**(8*p+S) for (p,S),j in cur.items())
        cur=nxt

def generate(source,target):
    rr,ls=[],[]
    with gzip.open(source,'rt',encoding='utf-8') as stream:
        for i,(raw,f) in enumerate(zip(stream,itertools.product(B,repeat=9),strict=True)):
            j,cert=json.loads(raw)
            assert i==j
            if cert[0] in ('ranking','layered'):
                r=cert[1]
                n=sum(z*3**p for p,z in enumerate(r))
                if cert[0]=='ranking':
                    rr.append(i+32768*n)
                else:
                    ls.append((i,n,*[cap_array(f,r,k) for k in B]))
    txt='''import P10.ThreeRankBuckets

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace P10.ThreeLower

'''
    txt+='def strictRows : List Nat := '+str(rr)+'\n\n'
    txt+='def layerRows : List LayerRow := [\n'
    for row in ls:
        txt+='  ⟨'+','.join(map(str,row))+'⟩,\n'
    txt+='''  ]

def strictCodes : List Nat := strictRows.map tableCode
def layerCodes : List Nat := layerRows.map LayerRow.code

theorem strictRows_checked : strictRows.all strictAccepts=true := by decide +kernel
theorem layerRows_checked : layerRows.all LayerRow.accepts=true := by decide +kernel

theorem rankBucket_counts : strictCodes.length=12 ∧ layerCodes.length=12 := by decide +kernel

theorem strictBucket_sound (n : Nat) (hn : n ∈ strictCodes) :
    ∃ ρ : A → Nat, (∀ x, ρ x≤2) ∧ CostRanking (namedBinaryObserver (table n)) ρ := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
  exact strictAccepts_sound _ (List.all_eq_true.mp strictRows_checked _ hr)

theorem layeredBucket_sound (n : Nat) (hn : n ∈ layerCodes) :
    let a := namedBinaryObserver (table n)
    ∃ ρ : A → Nat, (∀ p, ρ p≤2) ∧ RankAdmissible a ρ ∧
      ∀ k, LayerCancellationBound a ρ k 4 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
  exact r.sound (List.all_eq_true.mp layerRows_checked _ hr)

end P10.ThreeLower
'''
    target.write_text(txt)

if __name__=='__main__':
    generate(Path(sys.argv[1]),Path(sys.argv[2]))
