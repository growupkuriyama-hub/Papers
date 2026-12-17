import P10.GroupWords
import P10.Thickness
import Mathlib.Data.List.Nodup

namespace P10

open scoped BigOperators
namespace GroupWord
variable {H : Type} {G : Type*} [Group G]

-- Each entry retains the label of the corresponding conjugated switch.
def labelledDeltas (p0 p1 : H → G) : G → GroupWord H G → List (H × G)
  | _, [] => []
  | x, .constant g :: w => labelledDeltas p0 p1 (x*g) w
  | x, .letter i φ :: w =>
    let P := x * φ.run (p0 i)
    (i, P * ((φ.run (p0 i))⁻¹ * φ.run (p1 i)) * P⁻¹) ::
      labelledDeltas p0 p1 P w

@[simp] theorem labels_labelledDeltas (p0 p1 : H → G) (x : G) (w : GroupWord H G) :
    (labelledDeltas p0 p1 x w).map Prod.fst = w.letters := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => cases a <;> simp [labelledDeltas, letters, WordAtom.label?, ih]

def selectedDeltas [DecidableEq H] (U : Finset H) (ds : List (H × G)) : List G :=
  (ds.filter fun h => decide (h.1 ∈ U)).map Prod.snd

theorem value_switch [DecidableEq H] (U : Finset H) (p0 p1 : H → G)
    (x : G) (w : GroupWord H G) :
    x * value w (switchAt U p0 p1) =
      (selectedDeltas U (labelledDeltas p0 p1 x w)).prod * (x * value w p0) := by
  induction w generalizing x with
  | nil => simp [labelledDeltas, selectedDeltas]
  | cons a w ih =>
    cases a with
    | constant g =>
      simpa only [labelledDeltas,value_cons, WordAtom.eval, mul_assoc] using ih (x*g)
    | letter i φ =>
      by_cases h : i ∈ U
      · let P := x * φ.run (p0 i)
        let e := P * ((φ.run (p0 i))⁻¹ * φ.run (p1 i)) * P⁻¹
        have he : e * P = x * φ.run (p1 i) := by simp [e,P,mul_assoc]
        change x * (φ.run (switchAt U p0 p1 i) * value w (switchAt U p0 p1)) =
          (selectedDeltas U ((i,e)::labelledDeltas p0 p1 P w)).prod *
            (x * (φ.run (p0 i) * value w p0))
        simp only [switchAt, h, if_true]
        rw [← mul_assoc, ← he, mul_assoc, ih P]
        simp [selectedDeltas, h, P, mul_assoc]
      · simp [labelledDeltas, selectedDeltas, h, value_cons, WordAtom.eval, switchAt]
        simpa only [selectedDeltas, mul_assoc] using ih (x * φ.run (p0 i))

omit [Group G] in
private theorem select_sublist_by_unique_labels [DecidableEq H] {ys xs : List (H × G)}
    (hs : ys.Sublist xs) (hn : (xs.map Prod.fst).Nodup) :
    xs.filter (fun d => decide (d.1 ∈ (ys.map Prod.fst).toFinset)) = ys := by
  induction hs with
  | slnil => rfl
  | cons a hs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    have ha : a.1 ∉ _ := fun hm => hn.1 ((hs.map Prod.fst).subset hm)
    simp [ha, List.mem_toFinset, ih hn.2]
  | @cons₂ ys xs a hs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    have hhead : decide (a.1 ∈ ((a :: ys).map Prod.fst).toFinset) = true := by simp
    rw [List.filter_cons, hhead, if_pos rfl]
    congr 1
    calc
      _ = xs.filter (fun d => decide (d.1 ∈ (ys.map Prod.fst).toFinset)) := by
        apply List.filter_congr
        intro d hd
        have hd' : d.1 ∈ xs.map Prod.fst := List.mem_map_of_mem hd
        have hne : d.1 ≠ a.1 := fun he => hn.1 (he ▸ hd')
        simp [List.mem_toFinset,hne]
      _ = _ := ih hn.2

theorem exists_neutral_switch [Fintype H] [DecidableEq H]
    (w : GroupWord H G) (hlinear : ∀ i : H, w.letters.count i = 1)
    (p0 p1 : H → G) {κ : Nat} (hκ : ZeroProductBound G κ)
    (hcard : κ ≤ Fintype.card H) :
    ∃ U : Finset H, U.Nonempty ∧ value w (switchAt U p0 p1) = value w p0 := by
  classical
  let es := labelledDeltas p0 p1 1 w
  have hperm : w.letters.Perm (Finset.univ : Finset H).toList := by
    rw [List.perm_iff_count]
    intro i
    rw [hlinear i]
    exact (List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)).symm
  have hlen : es.length = Fintype.card H := by
    have hlabels := labels_labelledDeltas p0 p1 1 w
    change es.map Prod.fst = w.letters at hlabels
    simpa only [← hlabels, List.length_map, Finset.length_toList, Finset.card_univ] using hperm.length_eq
  have hnodup : (es.map Prod.fst).Nodup := by
    simpa [es] using hperm.nodup_iff.mpr (Finset.nodup_toList _)
  obtain ⟨zs, hzs, hz, hp⟩ := hκ (es.map Prod.snd) (by simpa [hlen] using hcard)
  obtain ⟨ys, hs, he⟩ := List.sublist_map_iff.mp hzs
  let U := (ys.map Prod.fst).toFinset
  have hU : U.Nonempty := by
    cases ys with
    | nil => exact False.elim (hz (by simpa using he))
    | cons y rest => exact ⟨y.1, by simp [U]⟩
  refine ⟨U,hU,?_⟩
  have hselect : selectedDeltas U es = zs := by
    unfold selectedDeltas U
    rw [select_sublist_by_unique_labels hs hnodup, he]
  have hh := value_switch U p0 p1 1 w
  change 1 * value w (switchAt U p0 p1) =
    (selectedDeltas U es).prod * (1 * value w p0) at hh
  simpa only [hselect,hp,one_mul] using hh

end GroupWord
end P10
