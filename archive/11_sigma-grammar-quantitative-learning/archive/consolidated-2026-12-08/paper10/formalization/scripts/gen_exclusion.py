"""Export closure supersets for the proper-support-only certificates."""
from pathlib import Path
from collections import Counter
from export_lower import B, traces
import gzip
import itertools
import json
import sys

def map_code(u):
    return sum(v*3**i for i,v in enumerate(u))

def generate(source, target):
    rr=[]
    with gzip.open(source, 'rt', encoding='utf-8') as stream:
        for i,(raw,f) in enumerate(zip(stream,itertools.product(B,repeat=9),strict=True)):
            j,cert=json.loads(raw)
            assert i==j
            if cert[0]=='relative':
                rr.append((i,sorted(map_code(u) for u in traces(f))))
    print('unary closure sizes:',Counter(len(x[1]) for x in rr))
    text='''import P10.ThreeAbsoluteExclusion
import P10.ThreeCorpus.AllLower

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace P10.ThreeLower

structure ExclusionRow where
  code : Nat
  maps : List Nat
  checked : absoluteExclusion (table code) maps = true

def exclusionCatalog : List ExclusionRow := [
'''
    for i,ms in rr:
        text+=f'  ⟨{i}, {ms}, by decide +kernel⟩,\n'
    text+='''  ]

theorem exclusionCatalog_matches_lower :
    exclusionCatalog.map ExclusionRow.code =
    lowerCatalog.flatMap (fun b =>
      (b.rows.filter (fun r => supportCode r ≠ 7)).map tableCode) := by decide +kernel

theorem exclusionCatalog_count : exclusionCatalog.length = 24 := by decide +kernel

theorem no_absolute_where_proper (b : Batch) (hb : b ∈ lowerCatalog) (r : Nat)
    (hr : r ∈ b.rows) (hs : supportCode r ≠ 7) :
    ¬ HasAbsolute (table (tableCode r)) := by
  have h : tableCode r ∈ exclusionCatalog.map ExclusionRow.code := by
    rw [exclusionCatalog_matches_lower]
    exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr
      ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hs⟩,rfl⟩⟩
  obtain ⟨row,_,he⟩ := List.mem_map.mp h
  exact he ▸ absoluteExclusion_sound _ _ row.checked

end P10.ThreeLower
'''
    target.write_text(text)

if __name__=='__main__':
    generate(Path(sys.argv[1]),Path(sys.argv[2]))
