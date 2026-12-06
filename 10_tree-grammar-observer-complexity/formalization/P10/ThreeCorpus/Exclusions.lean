import P10.ThreeAbsoluteExclusion
import P10.ThreeCorpus.AllLower

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace P10.ThreeLower

structure ExclusionRow where
  code : Nat
  maps : List Nat
  checked : absoluteExclusion (table code) maps = true

def exclusionCatalog : List ExclusionRow := [
  ⟨1618, [8, 17, 18, 21, 22], by decide +kernel⟩,
  ⟨1780, [8, 17, 18, 19, 21, 22], by decide +kernel⟩,
  ⟨2624, [3, 10, 16, 21, 23], by decide +kernel⟩,
  ⟨2640, [3, 5, 10, 16, 21, 23], by decide +kernel⟩,
  ⟨3724, [8, 17, 18, 19, 21, 22], by decide +kernel⟩,
  ⟨3938, [3, 10, 16, 21, 23], by decide +kernel⟩,
  ⟨4047, [8, 17, 18, 21, 22], by decide +kernel⟩,
  ⟨4080, [3, 5, 10, 16, 21, 23], by decide +kernel⟩,
  ⟨6704, [1, 2, 12, 21, 24], by decide +kernel⟩,
  ⟨6758, [1, 2, 12, 15, 21, 24], by decide +kernel⟩,
  ⟨6782, [1, 2, 12, 15, 21, 24], by decide +kernel⟩,
  ⟨6784, [1, 2, 12, 15, 21, 24], by decide +kernel⟩,
  ⟨8098, [8, 17, 18, 19, 21, 22], by decide +kernel⟩,
  ⟨8421, [8, 17, 18, 19, 21, 22], by decide +kernel⟩,
  ⟨10365, [8, 17, 18, 19, 21, 22], by decide +kernel⟩,
  ⟨10527, [8, 17, 18, 19, 21, 22], by decide +kernel⟩,
  ⟨13235, [1, 2, 12, 21, 24], by decide +kernel⟩,
  ⟨13237, [1, 2, 12, 15, 21, 24], by decide +kernel⟩,
  ⟨13261, [1, 2, 12, 15, 21, 24], by decide +kernel⟩,
  ⟨13315, [1, 2, 12, 15, 21, 24], by decide +kernel⟩,
  ⟨15602, [3, 5, 10, 16, 21, 23], by decide +kernel⟩,
  ⟨15744, [3, 5, 10, 16, 21, 23], by decide +kernel⟩,
  ⟨17042, [3, 5, 10, 16, 21, 23], by decide +kernel⟩,
  ⟨17058, [3, 5, 10, 16, 21, 23], by decide +kernel⟩,
  ]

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
