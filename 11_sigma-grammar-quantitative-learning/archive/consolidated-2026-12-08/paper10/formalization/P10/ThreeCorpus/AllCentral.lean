import P10.ThreeCorpus.Central00
import P10.ThreeCorpus.Central01
import P10.ThreeCorpus.Central02
import P10.ThreeCorpus.Central03
import P10.ThreeCorpus.Central04
import P10.ThreeCorpus.Central05
import P10.ThreeCorpus.Central06
import P10.ThreeCorpus.Central07
import P10.ThreeCorpus.Central08
import P10.ThreeCorpus.Central09
import P10.ThreeCorpus.Central10
import P10.ThreeCorpus.Central11
import P10.ThreeCorpus.Central12
import P10.ThreeCorpus.Central13
import P10.ThreeCorpus.Central14

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace P10.ThreeLower

def centralCatalog : List CentralBatch := centralBlock0 ++ centralBlock1 ++ centralBlock2 ++ centralBlock3 ++ centralBlock4 ++ centralBlock5 ++ centralBlock6 ++ centralBlock7 ++ centralBlock8 ++ centralBlock9 ++ centralBlock10 ++ centralBlock11 ++ centralBlock12 ++ centralBlock13 ++ centralBlock14

def centralCodes : List Nat := centralCatalog.flatMap (fun c => c.rows.map CentralRow.code)

theorem centralCatalog_count : centralCodes.length = 1077 := by decide +kernel

theorem centralCatalog_tower (n : Nat) (h : n ∈ centralCodes) :
    ∃ layers, SequentialTower (semigroupSignature A) 3 A (namedBinaryObserver (table n)) layers := by
  obtain ⟨b,_,hn⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
  exact r.tower (List.all_eq_true.mp b.checked r hr)

end P10.ThreeLower
