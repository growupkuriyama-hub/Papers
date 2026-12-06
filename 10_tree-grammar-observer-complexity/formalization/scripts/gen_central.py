"""Generate finite term-matrix closure certificates for the 1,077 upper rows."""
from pathlib import Path
from export_lower import B
import gzip
import itertools
import json
import sys

def matrix_closure(f, below, above):
    pairs=list(itertools.product(B,repeat=2))
    seen={(x,x,y,y) for x,y in pairs if above[x]==above[y]}
    seen|={(x,y,x,y) for x,y in pairs if above[x]==above[y]}
    queue=sorted(seen)
    for i,x in enumerate(queue):
        assert below[x[0]]!=below[x[1]] or below[x[2]]==below[x[3]]
        for j in range(i+1):
            y=queue[j]
            for a,b in ((x,y),(y,x)):
                z=tuple(f[3*u+v] for u,v in zip(a,b))
                if z not in seen:
                    queue.append(z)
                    seen.add(z)
    return sum(1<<sum(x*3**k for k,x in enumerate(t)) for t in seen)

def generate(source,target):
    rows=[]
    with gzip.open(source, 'rt', encoding='utf-8') as stream:
        for i,(raw,f) in enumerate(zip(stream,itertools.product(B,repeat=9),strict=True)):
            j,cert=json.loads(raw)
            assert i==j
            if cert[-1]!='solvable':
                continue
            chain=cert[-2]
            ident=(0,1,2)
            top=(0,0,0)
            if len(chain)==1:
                rows.append((i,0,0,matrix_closure(f,ident,top)))
            else:
                q=chain[0]
                mask=sum(1<<x for x in B if q[x]!=0)
                rows.append((i,mask,matrix_closure(f,ident,q),matrix_closure(f,q,top)))
    print('central rows:',len(rows))
    names=[]
    for offset in range(0,len(rows),72):
        name=f'Central{offset//72:02}'
        names.append(name)
        text='''import P10.ThreeCentral

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace P10.ThreeLower

'''
        text+=f'def centralBlock{offset//72} : List CentralBatch := [\n'
        for k in range(offset,min(offset+72,len(rows)),12):
            group=rows[k:min(k+12,len(rows))]
            text+='  ⟨[\n'
            text+='\n'.join(f'    ⟨{i},{b},{u},{v}⟩'+(',' if j+1<len(group) else '') for j,(i,b,u,v) in enumerate(group))
            text+='\n  ], by decide +kernel⟩,\n'
        text+='  ]\n\nend P10.ThreeLower\n'
        target.with_name(name+'.lean').write_text(text)
    text=''.join(f'import P10.ThreeCorpus.{name}\n' for name in names)
    text+='\nset_option maxRecDepth 20000\nset_option maxHeartbeats 0\n\nnamespace P10.ThreeLower\n\n'
    text+='def centralCatalog : List CentralBatch := '+' ++ '.join(f'centralBlock{i}' for i in range(len(names)))+'\n\n'
    text+='''def centralCodes : List Nat := centralCatalog.flatMap (fun c => c.rows.map CentralRow.code)

theorem centralCatalog_count : centralCodes.length = 1077 := by decide +kernel

theorem centralCatalog_tower (n : Nat) (h : n ∈ centralCodes) :
    ∃ layers, SequentialTower (semigroupSignature A) 3 A (namedBinaryObserver (table n)) layers := by
  obtain ⟨b,_,hn⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
  exact r.tower (List.all_eq_true.mp b.checked r hr)

end P10.ThreeLower
'''
    target.write_text(text)

if __name__=='__main__':
    generate(Path(sys.argv[1]),Path(sys.argv[2]))
