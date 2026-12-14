import P13.PhysicalInitHandoff
import P13.PhysicalTableRead.TwoTrackWideValue

/-! Physical bank extension by one high zero row, with an exact
first exit and preservation of every counter. It starts at the old
right delimiter and stops at the new one, with the input head fixed. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)

def appendRowProgram (C : ℕ) : Source (C+2) 1 where
  initial := 0
  action p _ v _ :=
    if h : p.val<C then .next ⟨p.val+1,by omega⟩ (payload false) .stay .right
    else if p.val=C then .next (Fin.last (C+1)) marker .stay .stay
    else .next p v .stay .stay

def appendRowExit {C : ℕ} (p : Fin (C+2)) : Bool := p.val=C+1

def appendRowAt {C n : ℕ} (p : Fin (C+2)) (i : Fin (n+2)) (j : ℕ)
    (t : ℕ→Symbol) : Config (C+2) n := some (some (p,i,j,t))

theorem row_emission {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (j fuel : ℕ)
    (t : ℕ→Symbol) (p : Fin (C+2)) (h : p.val+fuel=C) :
    ∃ u, FirstExit (appendRowProgram C) x appendRowExit (appendRowAt p i j t)
        (List.replicate (fuel+1) 0) (appendRowAt (Fin.last (C+1)) i (j+fuel) u) ∧
      BoundedTrace (appendRowProgram C) x (j+fuel) (appendRowAt p i j t) (List.replicate (fuel+1) 0) ∧
      u (j+fuel)=marker ∧ (∀ k,j≤k→k<j+fuel→u k=payload false) ∧
      (∀ k,k<j ∨ j+fuel<k→u k=t k) := by
  induction fuel generalizing p j t with
  | zero =>
    have hC : p.val=C := by omega
    have hLT : ¬p.val<C := by omega
    have hStep : TwoTrack.step (appendRowProgram C) x (appendRowAt p i j t) 0 =
        appendRowAt (Fin.last (C+1)) i j (put t j marker) := by
      simp [TwoTrack.step,appendRowAt,appendRowProgram,hC,hLT,move,moveNat]
    simp only [Nat.add_zero,List.replicate_succ,List.replicate_zero]
    refine ⟨put t j marker,.more ?_ ?_,.cons le_rfl ?_,by simp [put],by omega,?_⟩
    · simp [atExit,appendRowExit,appendRowAt,hC]
    · rw [hStep]
      exact .done (by simp [atExit,appendRowAt,appendRowExit])
    · rw [hStep]
      exact .nil le_rfl
    · intro k hk
      exact if_neg (by omega)
  | succ fuel ih =>
    have hLT : p.val<C := by omega
    let p' : Fin (C+2) := ⟨p.val+1,by omega⟩
    let t' := put t j (payload false)
    have hStep : TwoTrack.step (appendRowProgram C) x (appendRowAt p i j t) 0 =
        appendRowAt p' i (j+1) t' := by
      simp [TwoTrack.step,appendRowAt,appendRowProgram,hLT,move,moveNat,p',t']
    obtain ⟨u,hE,hB,hR,hZero,hKeep⟩ := ih (j+1) t' p' (by dsimp [p']; omega)
    have he : j+1+fuel=j+(fuel+1) := by omega
    rw [he] at hE hB hR hZero hKeep
    simp only [List.replicate_succ (n:=fuel+1)]
    refine ⟨u,.more ?_ ?_,.cons ?_ ?_,hR,?_,?_⟩
    · simp [atExit,appendRowAt,appendRowExit,show p.val≠C+1 by omega]
    · rw [hStep]
      exact hE
    · change j≤j+(fuel+1)
      omega
    · rw [hStep]
      exact hB
    · intro k hj hk
      by_cases he : k=j
      · subst k
        rw [hKeep j (.inl (by omega))]
        simp [put,t']
      · exact hZero k (by omega) hk
    · intro k hk
      have hNe : k≠j := by omega
      exact (hKeep k (by omega)).trans (if_neg hNe)

private theorem payload_append_row {C : ℕ} {u : ℕ→Symbol} {j : ℕ}
    (ws : List (Row C)) (a : Row C) (hw : Rows u j ws)
    (hr : RowBits u (j+C*ws.length) a) : Rows u j (ws++[a]) := by
  induction hw with
  | nil => exact .cons (by simpa using hr) (.nil _)
  | @cons j a' ws hw hs ih =>
    refine .cons hw (ih ?_)
    convert hr using 1
    simp only [List.length_cons,Nat.mul_succ]
    omega

private theorem value_append_zero (bs : List Bool) :
    value (bs++[false])=value bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [value,ih]

theorem append_zero_counter_row {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (origin : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (hl : t origin=marker) (hRows : Rows t (origin+1) ws) :
    let j := origin+1+C*ws.length
    let out := ws++[fun _ => false]
    ∃ u, FirstExit (appendRowProgram C) x appendRowExit (appendRowAt 0 i j t)
        (List.replicate (C+1) 0) (appendRowAt (Fin.last (C+1)) i (j+C) u) ∧
      BoundedTrace (appendRowProgram C) x (j+C) (appendRowAt 0 i j t) (List.replicate (C+1) 0) ∧
      Rows u (origin+1) out ∧ u origin=marker ∧ u (origin+1+C*out.length)=marker ∧
      (∀ k,value (column k out)=value (column k ws)) := by
  let j := origin+1+C*ws.length
  obtain ⟨u,hE,hB,hr,hZero,hKeep⟩ := row_emission x i j C t (0 : Fin (C+2)) (by simp)
  refine ⟨u,hE,hB,?_,(hKeep _ (.inl (by dsimp [j]; omega))).trans hl,?_,?_⟩
  · exact payload_append_row ws _ (hRows.congr (fun k _ h => hKeep k (.inl h)))
      (fun k => hZero (j+k.val) (by omega) (by have := k.isLt; omega))
  · simpa only [List.length_append,List.length_singleton,Nat.mul_add,Nat.mul_one,Nat.add_assoc,j] using hr
  · intro k
    change value ((ws++[fun (_ : Fin C) => false]).map (· k))=_
    rw [List.map_append]
    exact value_append_zero _

end P13.Diagnostics.Indexed.PhysicalAdapter
