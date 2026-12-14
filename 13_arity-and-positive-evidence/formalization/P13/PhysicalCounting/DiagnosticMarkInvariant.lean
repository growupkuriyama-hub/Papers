import P13.PhysicalCounting.DiagnosticMarkRows

/-! The row-mark state invariant connects the physical selected-cell
write to the finite original row list. One exact countdown measure
is spent per mark, and all nonscratch binary columns are preserved. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (payload)

def markOne {C : ℕ} (tag : Fin C) : List (Row C)→List (Row C)
  | [] => []
  | w::ws => if w tag then w::markOne tag ws else writeCol tag true w::ws

def unmarked {C : ℕ} (tag : Fin C) (ws : List (Row C)) : ℕ :=
  (ws.filter (fun w => !(w tag))).length

theorem mark_one_length {C : ℕ} (tag : Fin C) (ws : List (Row C)) :
    (markOne tag ws).length=ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => cases h : w tag <;> simp [markOne,h,ih]

theorem first_untagged_none_iff {C : ℕ} (tag : Fin C) (ws : List (Row C)) :
    firstUntagged tag ws=none ↔ unmarked tag ws=0 := by
  induction ws with
  | nil => simp [firstUntagged,unmarked]
  | cons w ws ih =>
    cases h : w tag
    · simp [firstUntagged,unmarked,h]
    · simpa [firstUntagged,unmarked,h,Option.map_eq_none_iff] using ih

theorem first_untagged_lt {C : ℕ} (tag : Fin C) (ws : List (Row C)) (r : ℕ)
    (h : firstUntagged tag ws=some r) : r<ws.length := by
  induction ws generalizing r with
  | nil => cases h
  | cons w ws ih =>
    cases hb : w tag
    · simp [firstUntagged,hb] at h
      subst r
      simp
    · cases hs : firstUntagged tag ws with
      | none => simp [firstUntagged,hb,hs] at h
      | some q =>
        simp [firstUntagged,hb,hs] at h
        subst r
        exact Nat.succ_lt_succ (ih q hs)

theorem mark_spends_one {C : ℕ} (tag : Fin C) (ws : List (Row C)) (r : ℕ)
    (h : firstUntagged tag ws=some r) :
    unmarked tag (markOne tag ws)+1=unmarked tag ws := by
  induction ws generalizing r with
  | nil => cases h
  | cons w ws ih =>
    cases hb : w tag
    · simp [unmarked,markOne,hb,writeCol]
    · cases hs : firstUntagged tag ws with
      | none => simp [firstUntagged,hb,hs] at h
      | some q =>
        simpa [unmarked,markOne,hb] using ih q hs

theorem mark_preserves_column {C : ℕ} (tag k : Fin C) (hs : k≠tag) (ws : List (Row C)) :
    column k (markOne tag ws)=column k ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases h : w tag
    · simp [markOne,h,column,writeCol,hs]
    · simp only [markOne,h,if_true,column,List.map_cons] at ih ⊢
      rw [ih]

theorem mark_one_rows {C : ℕ} (hc : 1<C) (t : ℕ→Symbol) (ws : List (Row C)) (j r : ℕ)
    (hs : Rows t j ws) (h : firstUntagged (⟨1,hc⟩ : Fin C) ws=some r) :
    Rows (put t (j+C*r+1) (payload true)) j (markOne ⟨1,hc⟩ ws) := by
  let tag : Fin C := ⟨1,hc⟩
  induction hs generalizing r with
  | nil j => cases h
  | @cons j w ws hw hs ih =>
    cases hb : w tag
    · have hr : r=0 := by
        change firstUntagged tag (w::ws)=some r at h
        simpa [firstUntagged,hb,eq_comm] using h
      subst r
      simp only [Nat.mul_zero,Nat.add_zero]
      change Rows (put t (j+1) (payload true)) j (markOne tag (w::ws))
      rw [markOne,hb]
      simp only [Bool.false_eq_true,if_false]
      apply Rows.cons
      · intro k
        by_cases hk : k=tag
        · subst k
          simp [tag,put,writeCol]
        · have hNe : j+k.val≠j+1 := by
            intro he
            exact hk (Fin.ext (by dsimp [tag]; omega))
          rw [show put t (j+1) (payload true) (j+k.val)=t (j+k.val) from if_neg hNe,hw k]
          simp [writeCol,hk]
      · exact hs.congr (fun z hZ _ => if_neg (by omega))
    · change firstUntagged tag (w::ws)=some r at h
      cases he : firstUntagged tag ws with
      | none => simp [firstUntagged,hb,he] at h
      | some q =>
        simp [firstUntagged,hb,he] at h
        subst r
        have hEq : j+C*(q+1)+1=j+C+C*q+1 := by rw [Nat.mul_succ]; omega
        change Rows (put t (j+C*(q+1)+1) (payload true)) j (markOne tag (w::ws))
        rw [markOne,hb,hEq]
        simp only [if_true]
        refine .cons ?_ (ih q he)
        intro k
        have hk := k.isLt
        exact (if_neg (by omega)).trans (hw k)

end P13.Diagnostics.Indexed.PhysicalAdapter
