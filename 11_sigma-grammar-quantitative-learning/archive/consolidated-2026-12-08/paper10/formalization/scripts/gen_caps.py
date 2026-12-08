"""Export verified-cancellation candidate arrays for the 837 cancellation rows."""
from pathlib import Path
from export_lower import B
import gzip
import itertools
import json
import sys

def cap_array(f):
    d=set(f)
    current={(p,1<<q):1 for p,q in itertools.product(d,repeat=2) if p!=q}
    while True:
        nxt=current.copy()
        states=[(p,L,j) for (p,L),j in current.items()]+[(p,0,0) for p in B]
        for (x,L,a),(y,R,b) in itertools.product(states,repeat=2):
            if a+b==0:
                continue
            p=f[3*x+y]
            support=0
            for u,v in itertools.product(B,repeat=2):
                if ((L>>u)&1 and (v==y or (R>>v)&1)) or (u==x and (R>>v)&1):
                    support |= 1<<f[3*u+v]
            if support & (1<<p)==0:
                nxt[p,support]=max(nxt.get((p,support),0),min(3,a+b))
        if nxt==current:
            assert max(nxt.values(),default=0)<3
            return sum(j*3**(8*p+L) for (p,L),j in nxt.items())
        current=nxt

def generate(source, target):
    rr=[]
    with gzip.open(source,'rt',encoding='utf-8') as stream:
        for i,(raw,f) in enumerate(zip(stream,itertools.product(B,repeat=9),strict=True)):
            j,cert=json.loads(raw)
            assert i==j
            if cert[0]=='cancellation':
                rr.append(i+32768*cap_array(f))
    print('cancellation rows:',len(rr))
    names=[]
    for base in range(0,len(rr),120):
        name=f'Caps{base//120:02}'
        names.append(name)
        block='import P10.ThreeCapCorpus\n\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\nnamespace P10.ThreeLower\n\n'
        block+=f'def capBlock{base//120} : List CapBatch := [\n'
        end=min(base+120,len(rr))
        for offset in range(base,end,24):
            block+='  ⟨[\n'
            batch=rr[offset:min(offset+24,end)]
            for k in range(0,len(batch),8):
                block+='    '+', '.join(map(str,batch[k:k+8]))+(',\n' if k+8<len(batch) else '\n')
            block+='  ], by decide +kernel⟩,\n'
        block+='  ]\n\nend P10.ThreeLower\n'
        target.with_name(name+'.lean').write_text(block)
    text=''.join(f'import P10.ThreeCorpus.{name}\n' for name in names)
    text+='\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\nnamespace P10.ThreeLower\n\n'
    text+='def capCatalog : List CapBatch := '+' ++ '.join(f'capBlock{i}' for i in range(len(names)))+'\n\n'
    text+='''def capCodes : List Nat := capCatalog.flatMap (fun c => c.rows.map tableCode)

theorem capCatalog_counts : capCodes.length = 837 ∧ increasing (capCatalog.flatMap CapBatch.rows)=true := by
  decide +kernel

theorem capCatalog_verified : capCodes.Nodup ∧
    (∀ n ∈ capCodes, n<19683 ∧ CancellationBound (namedBinaryObserver (table n)) 3) := by
  have h := increasing_sorted _ capCatalog_counts.2
  rw [List.map_flatMap] at h
  refine ⟨h.imp (fun ht => Nat.ne_of_lt ht),?_⟩
  intro n hn
  obtain ⟨b,_,hn⟩ := List.mem_flatMap.mp hn
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
  have hv := List.all_eq_true.mp b.checked r hr
  have hrange := hv
  rw [capAccepts,Bool.and_eq_true] at hrange
  exact ⟨of_decide_eq_true hrange.1,capAccepts_sound r hv⟩

end P10.ThreeLower
'''
    target.write_text(text)

if __name__=='__main__':
    generate(Path(sys.argv[1]),Path(sys.argv[2]))
