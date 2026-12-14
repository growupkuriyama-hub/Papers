import P13.PhysicalBankBoundary
import P13.PhysicalFirstExitLink

/-! Walk back through an existing bank without changing any cell.
Starting on the right delimiter is a separate state, so it cannot
be mistaken for the left delimiter even when the bank is empty. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload)

def returnAcross : Source 3 1 where
  initial := 0
  action p _ v _ :=
    if p=0 then
      if v=marker then .next 1 v .stay .left else .reject
    else if p=1 then
      if v.1 then .next 1 v .stay .left
      else if v=marker then .next 2 v .stay .right else .reject
    else .next p v .stay .stay

def returnExit (p : Fin 3) : Bool := p=2

def returnAt {n : ℕ} (p : Fin 3) (i : Fin (n+2)) (h : ℕ) (t : ℕ→Symbol) : Config 3 n :=
  some (some (p,i,h,t))

private theorem return_scan {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (b w : ℕ) (t : ℕ→Symbol) (hl : t b=marker)
    (hw : ∀ j,b<j → j≤b+w → (t j).1=true) :
    let as := List.replicate (w+1) (0 : Fin 1)
    FirstExit returnAcross x returnExit (returnAt 1 i (b+w) t) as (returnAt 2 i (b+1) t) ∧
    BoundedTrace returnAcross x (b+w+1) (returnAt 1 i (b+w) t) as := by
  induction w with
  | zero =>
    have h : TwoTrack.step returnAcross x (returnAt 1 i b t) 0=returnAt 2 i (b+1) t := by
      simp [TwoTrack.step,returnAcross,returnAt,hl,marker,move,moveNat]
      simpa only [hl,marker] using Counter.put_same t b
    change FirstExit _ _ _ (returnAt 1 i b t) [0] _ ∧ BoundedTrace _ _ (b+1) _ _
    refine ⟨.more rfl ?_,.cons (show b≤b+1 by omega) ?_⟩
    · rw [h]; exact .done rfl
    · change BoundedTrace _ _ _ (TwoTrack.step returnAcross x (returnAt 1 i b t) 0) []
      rw [h]; exact .nil le_rfl
  | succ w ih =>
    have hPos : b+(w+1)≠0 := by omega
    have hP := hw (b+(w+1)) (by omega) le_rfl
    have h : TwoTrack.step returnAcross x (returnAt 1 i (b+(w+1)) t) 0=returnAt 1 i (b+w) t := by
      simp [TwoTrack.step,returnAcross,returnAt,hP,move,moveNat,hPos,Counter.put_same,
        show b+(w+1)-1=b+w by omega]
    obtain ⟨hE,hS⟩ := ih (fun j hj hJ => hw j hj (by omega))
    simp only [Nat.succ_eq_add_one,List.replicate_succ]
    refine ⟨.more rfl ?_,.cons (show b+(w+1)≤b+(w+1)+1 by omega) ?_⟩
    · rw [h]; exact hE
    · rw [h]; exact hS.mono (by omega)

theorem bank_return_first {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let cap := b+1+C*ws.length
    let as := List.replicate (C*ws.length+2) (0 : Fin 1)
    FirstExit returnAcross x returnExit (returnAt 0 i cap t) as (returnAt 2 i (b+1) t) ∧
      BoundedTrace returnAcross x cap (returnAt 0 i cap t) as := by
  let L := C*ws.length
  let cap := b+1+L
  have hNZ : cap≠0 := by dsimp [cap]; omega
  have h : TwoTrack.step returnAcross x (returnAt 0 i cap t) 0=returnAt 1 i (b+L) t := by
    have hRight : t cap=marker := hr
    simp [TwoTrack.step,returnAcross,returnAt,hRight,move,moveNat,hNZ,
      show cap-1=b+L by dsimp [cap]; omega]
    simpa only [hRight] using Counter.put_same t cap
  obtain ⟨hE,hS⟩ := return_scan x i b L t hl (fun j hj hj' => by
    obtain ⟨v,hv⟩ := rows_payload hw j (by omega) (by dsimp [L] at hj'; omega)
    rw [hv]; rfl)
  change FirstExit _ _ _ _ (0::List.replicate (L+1) 0) _ ∧
    BoundedTrace _ _ cap _ (0::List.replicate (L+1) 0)
  refine ⟨.more rfl ?_,.cons (show cap≤cap from le_rfl) ?_⟩
  · rw [h]; exact hE
  · rw [h]
    simpa only [cap,Nat.add_right_comm] using hS

end P13.Diagnostics.Indexed.PhysicalAdapter
