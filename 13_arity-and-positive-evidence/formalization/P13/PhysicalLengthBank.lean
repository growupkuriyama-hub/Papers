import P13.PhysicalInitialize.TwoTrackBankPower
import P13.PhysicalTableRead.TwoTrackWideBank

/-! The blank input-length routine produces the very same row
predicate required by the physical register commands. No auxiliary
register, external length parameter, or assumed tape image is used. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open TwoTrack.RowStride (widenN maxIndex encodeN spreadN)

def lengthRows (C : ℕ) (w : List Bool) : List (Row C) :=
  w.map (fun v p => if p.val=0 then v else false)

theorem lengthRows_length (C : ℕ) (w : List Bool) : (lengthRows C w).length=w.length :=
  List.length_map ..

theorem lengthRows_value {C : ℕ} (w : List Bool) (p : Fin C) :
    value (column p (lengthRows C w))=if p.val=0 then value w else 0 := by
  induction w with
  | nil => simp [column,lengthRows,value]
  | cons v w ih =>
    have H : column p (lengthRows C (v::w))=(if p.val=0 then v else false)::column p (lengthRows C w) := rfl
    rw [H]
    by_cases h : p.val=0 <;> simp [value,ih,h]

theorem lengthRows_replay {C : ℕ} (t : ℕ→Symbol) (start : ℕ) (w : List Bool)
    (h : ∀ (i : Fin w.length) (p : Fin C),
      t (start+C*i.val+p.val)=payload (if p.val=0 then w.get i else false)) :
    Rows t start (lengthRows C w) := by
  induction w generalizing start with
  | nil => exact .nil _
  | cons v w ih =>
    apply Rows.cons
    · intro p
      simpa only [Nat.mul_zero,Nat.add_zero,List.get_cons_zero] using h ⟨0,by simp⟩ p
    · refine ih (start+C) (fun i p => ?_)
      have he := h i.succ p
      change t (start+C*(i.val+1)+p.val)=payload (if p.val=0 then w.get i else false) at he
      rw [Nat.mul_succ,show start+(C*i.val+C)+p.val=start+C+C*i.val+p.val by omega] at he
      exact he

theorem compiled_blank_length_bank {n : ℕ} (input : Fin n→Bool) (r : ℕ) :
    let C := 2^r
    let b := C-1
    let M := widenN TwoTrack.Length.program r
    ∃ (as : List (Fin 1)) (t : ℕ→Symbol) (rows : List (Row C)),
      as.length≤(4*4^r)*(n*(2*TwoTrack.Length.width n+4)+3) ∧
      Within (compile M) input (2*C*(TwoTrack.Length.width n+2)-1)
        (unboundedStart (compile M)) as ∧
      read (unboundedStep (compile M) input) (unboundedStart (compile M)) as =
        encode (encodeN (TwoTrack.Length.live 6 (⟨n+1,by omega⟩ : Fin (n+2)) 0 t) r) ∧
      spreadN t r b=marker ∧ Rows (spreadN t r) (b+1) rows ∧
      spreadN t r (b+1+C*rows.length)=marker ∧
      rows.length=TwoTrack.Length.width n ∧
      (∀ p : Fin C,value (column p rows)=if p.val=0 then n else 0) := by
  obtain ⟨as,t,w,hT,hS,hRun,hL,hRows,hR,hValue,hWidth⟩ :=
    RowStride.compiled_bank_power input r
  have hC : 0<(2:ℕ)^r := Nat.pow_pos (by decide)
  have hMax := RowStride.maxIndex_cells (TwoTrack.Length.width n+1) r
  rw [show TwoTrack.Length.width n+1+1=TwoTrack.Length.width n+2 by omega] at hMax
  have hBound : 2*maxIndex (TwoTrack.Length.width n+1) r+1=
      2*2^r*(TwoTrack.Length.width n+2)-1 := by
    rw [Nat.mul_assoc]
    omega
  rw [hBound] at hS
  refine ⟨as,t,lengthRows (2^r) w,hT,hS,hRun,hL,?_,?_,?_,?_⟩
  · apply lengthRows_replay
    intro i p
    rw [show 2^r-1+1=2^r by omega,show 2^r+2^r*i.val=2^r*(i.val+1) by rw [Nat.mul_succ,Nat.add_comm]]
    exact hRows i p
  · rw [lengthRows_length,show 2^r-1+1=2^r by omega,
      show 2^r+2^r*w.length=2^r*(w.length+1) by rw [Nat.mul_succ,Nat.add_comm]]
    exact hR
  · exact (lengthRows_length _ _).trans hWidth
  · intro p
    rw [lengthRows_value,hValue]

end P13.Diagnostics.Indexed.PhysicalAdapter
