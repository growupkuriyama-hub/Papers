import P10.ThreeCorpus.Caps00
import P10.ThreeCorpus.Caps01
import P10.ThreeCorpus.Caps02
import P10.ThreeCorpus.Caps03
import P10.ThreeCorpus.Caps04
import P10.ThreeCorpus.Caps05
import P10.ThreeCorpus.Caps06

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace P10.ThreeLower

def capCatalog : List CapBatch := capBlock0 ++ capBlock1 ++ capBlock2 ++ capBlock3 ++ capBlock4 ++ capBlock5 ++ capBlock6

def capCodes : List Nat := capCatalog.flatMap (fun c => c.rows.map tableCode)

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
