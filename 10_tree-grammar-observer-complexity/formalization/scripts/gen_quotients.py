"""Export affine-quotient and same-fibre cancellation certificates."""
from pathlib import Path
from export_lower import B
import gzip
import itertools
import json
import sys

def case(f,q):
    fibres={q[x]:x for x in B}
    view=lambda x,y:q[f[3*fibres[x]+fibres[y]]]
    c=view(0,0)
    b=view(1,0)^c
    d=view(0,1)^c
    assert all(q[f[3*x+y]] == (c ^ (b&q[x]) ^ (d&q[y])) for x,y in itertools.product(B,repeat=2))
    nonleaf=set(f)
    cur={(x,1<<y):1 for x in nonleaf for y in B if y!=x and q[x]==q[y]}
    while True:
        nxt=cur.copy()
        st=[(p,S,k) for (p,S),k in cur.items()] + [(p,0,0) for p in B]
        for (x,L,a),(y,R,l) in itertools.product(st,repeat=2):
            if not a+l:
                continue
            p=f[3*x+y]
            S=0
            for u,v in itertools.product(B,repeat=2):
                if ((L>>u)&1 and (v==y or (R>>v)&1)) or ((R>>v)&1 and u==x):
                    S|=1<<f[3*u+v]
            if not ((S>>p)&1):
                nxt[p,S]=max(nxt.get((p,S),0),min(2,a+l))
        if nxt==cur:
            assert max(cur.values(),default=0)==1
            break
        cur=nxt
    return sum(q[x]<<x for x in B),c+2*b+4*d,sum(1<<(8*x+S) for x,S in cur)

def generate(source,target):
    rr=[]
    with gzip.open(source,'rt',encoding='utf-8') as stream:
        for i,(row,f) in enumerate(zip(stream,itertools.product(B,repeat=9),strict=True)):
            j,cert=json.loads(row)
            assert i==j
            if cert[0]=='congruence':
                p,flags,ds=case(f,cert[1])
                rr.append(i+32768*(p+8*(flags+8*ds)))
    txt='''import P10.ThreeQuotientBucket

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace P10.ThreeLower

structure QuotientBatch where
  rows : List Nat
  checked : rows.all quotientAccepts = true

def quotientCatalog : List QuotientBatch := [
'''
    for k in range(0,len(rr),24):
        txt+='  ⟨[\n'
        group=rr[k:k+24]
        for j in range(0,len(group),8):
            txt+='    '+', '.join(map(str,group[j:j+8]))+(',\n' if j+8<len(group) else '\n')
        txt+='  ], by decide +kernel⟩,\n'
    txt+='''  ]

def quotientCodes : List Nat := quotientCatalog.flatMap (fun b => b.rows.map tableCode)

theorem quotientCatalog_count : quotientCodes.length = 216 ∧
    increasing (quotientCatalog.flatMap QuotientBatch.rows)=true := by decide +kernel

theorem quotientCatalog_sound (n : Nat) (hn : n ∈ quotientCodes) :
    let a := namedBinaryObserver (table n)
    ∃ e : ObserverCongruence a, ∃ b : Algebra (semigroupSignature A) B2,
      BooleanAffine b ∧ (∃ E : ObserverEmbedding e.quotAlg b, Function.Surjective E.fn) ∧
        CongruenceCancellationBound e 2 ∧ ¬ CongruenceCancellationBound e 1 := by
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp hn
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  exact quotientAccepts_sound r (List.all_eq_true.mp b.checked r hr)

end P10.ThreeLower
'''
    target.write_text(txt)

if __name__=='__main__':
    generate(Path(sys.argv[1]),Path(sys.argv[2]))
