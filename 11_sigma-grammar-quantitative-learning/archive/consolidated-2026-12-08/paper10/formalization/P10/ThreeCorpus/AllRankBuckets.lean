import P10.ThreeRankBuckets

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace P10.ThreeLower

def strictRows : List Nat := [163893, 360805, 491893, 688613, 165357, 362773, 495277, 691997, 238501, 239965, 637549, 639517]

def layerRows : List LayerRow := [
  ⟨607,12,272,635806416896,0⟩,
  ⟨719,12,272,635806416896,0⟩,
  ⟨755,4,85899345920,151265552,0⟩,
  ⟨1523,4,85899345920,151265552,0⟩,
  ⟨2757,10,17039360,635655168272,0⟩,
  ⟨4725,10,17039360,635655168272,0⟩,
  ⟨5215,12,272,635806416896,0⟩,
  ⟨5327,12,272,635806416896,0⟩,
  ⟨9827,4,85899345920,151265552,0⟩,
  ⟨10595,4,85899345920,151265552,0⟩,
  ⟨17357,10,17039360,635655168272,0⟩,
  ⟨19325,10,17039360,635655168272,0⟩,
  ]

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
