import P13.PhysicalWriterLoop
import P13.PhysicalCounting.FleischerJackPayloadLoop

/-! A capped physical streaming loop independent of the sizes of its
component controllers. It consumes a first-return contract, not an
implementation, and never reads or stores its output history. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.WriteOnlyOutput

set_option autoImplicit false in
theorem certified_ordinal_payload {q n : ℕ}
    (W : SourceWriter q 1) (x : Fin n→Bool)
    (again done : Fin q→Bool) (ih : Fin (n+2)) (wh cap base limit : ℕ)
    (stable : ℕ → (ℕ→Symbol) → Prop) (bit : ℕ→Bool)
    (cost : ℕ → ℕ → Prop)
    (compose : ∀ k a b, cost 1 a → cost k b → cost (k+1) (a+b+1))
    (one : ∀ j t, base≤j → j<limit → stable j t →
      ∃ u pc debit,
        WriterCall W x (fun p => again p || done p) cap debit
          (alignedAt W.machine.initial ih wh t) (alignedAt pc ih wh u) [bit j] ∧
        again pc=decide (j+1≠limit) ∧ done pc=decide (j+1=limit) ∧
        stable (j+1) u ∧ cost 1 debit)
    (count start : ℕ) (t : ℕ→Symbol) (hStart : base≤start)
    (hStop : start+count+1=limit) (hst : stable start t) :
    ∃ u pc debit,
      WriterCall (loopWriter W again) x done cap debit
        (alignedAt W.machine.initial ih wh t) (alignedAt pc ih wh u)
        (fjPayloadTail bit start (count+1)) ∧
      stable limit u ∧ cost (count+1) debit := by
  induction count generalizing start t with
  | zero =>
    have hEq : start+1=limit := by omega
    obtain ⟨u,pc,debit,hC,_,hDone,hNext,hB⟩ := one start t hStart (by omega) hst
    have hd : atExit done (alignedAt pc ih wh u)=true := by
      change done pc=true
      simp [hDone,hEq]
    exact ⟨u,pc,debit,WriterCall.loop_finish (again:=again) hC hd,hEq ▸ hNext,hB⟩
  | succ count hTail =>
    obtain ⟨v,pcA,da,hA,hAgain,hDone,hNext,hB⟩ := one start t hStart (by omega) hst
    have hNe : start+1≠limit := by omega
    obtain ⟨u,pcB,db,hB',hStable,hDebit⟩ :=
      hTail (start+1) v (by omega) (by omega) hNext
    have ha : atExit again (alignedAt pcA ih wh v)=true := by
      change again pcA=true
      simp [hAgain,hNe]
    have hd : atExit done (alignedAt pcA ih wh v)=false := by
      change done pcA=false
      simp [hDone,hNe]
    exact ⟨u,pcB,da+db+1,WriterCall.loop_more 0 hA ha hd hB',hStable,compose (count+1) da db hB hDebit⟩

set_option autoImplicit false in
theorem metered_ordinal_payload {q n : ℕ}
    (W : SourceWriter q 1) (x : Fin n→Bool)
    (again done : Fin q→Bool) (ih : Fin (n+2)) (wh cap base limit B : ℕ)
    (stable : ℕ → (ℕ→Symbol) → Prop) (bit : ℕ→Bool)
    (one : ∀ j t, base≤j → j<limit → stable j t →
      ∃ u pc debit,
        WriterCall W x (fun p => again p || done p) cap debit
          (alignedAt W.machine.initial ih wh t) (alignedAt pc ih wh u) [bit j] ∧
        again pc=decide (j+1≠limit) ∧ done pc=decide (j+1=limit) ∧
        stable (j+1) u ∧ debit≤B)
    (count start : ℕ) (t : ℕ→Symbol) (hStart : base≤start)
    (hStop : start+count+1=limit) (hst : stable start t) :
    ∃ u pc debit,
      WriterCall (loopWriter W again) x done cap debit
        (alignedAt W.machine.initial ih wh t) (alignedAt pc ih wh u)
        (fjPayloadTail bit start (count+1)) ∧
      stable limit u ∧ debit+1≤(count+1)*(B+1) := by
  refine certified_ordinal_payload W x again done ih wh cap base limit stable bit
    (fun k d => d+1≤k*(B+1)) ?_ ?_ count start t hStart hStop hst
  · intro k a b ha hb
    rw [Nat.succ_mul]
    simp only [one_mul] at ha
    omega
  · intro j u hJ hLimit hU
    obtain ⟨v,pc,d,hC,hA,hD,hS,hB⟩ := one j u hJ hLimit hU
    exact ⟨v,pc,d,hC,hA,hD,hS,by simp only [one_mul]; omega⟩

set_option autoImplicit false in
theorem ordinal_payload {q n : ℕ}
    (W : SourceWriter q 1) (x : Fin n→Bool)
    (again done : Fin q→Bool) (ih : Fin (n+2)) (wh cap base limit : ℕ)
    (stable : ℕ → (ℕ→Symbol) → Prop) (bit : ℕ→Bool)
    (one : ∀ j t, base≤j → j<limit → stable j t →
      ∃ u pc debit,
        WriterCall W x (fun p => again p || done p) cap debit
          (alignedAt W.machine.initial ih wh t) (alignedAt pc ih wh u) [bit j] ∧
        again pc=decide (j+1≠limit) ∧ done pc=decide (j+1=limit) ∧
        stable (j+1) u)
    (count start : ℕ) (t : ℕ→Symbol) (hStart : base≤start)
    (hStop : start+count+1=limit) (hst : stable start t) :
    ∃ u pc debit,
      WriterCall (loopWriter W again) x done cap debit
        (alignedAt W.machine.initial ih wh t) (alignedAt pc ih wh u)
        (fjPayloadTail bit start (count+1)) ∧
      stable limit u := by
  obtain ⟨u,pc,d,hCall,hEnd,_⟩ := certified_ordinal_payload W x again done ih wh cap base limit stable bit
    (fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun j v hJ hLimit hU => by
      obtain ⟨y,p,k,hC,hA,hD,hS⟩ := one j v hJ hLimit hU
      exact ⟨y,p,k,hC,hA,hD,hS,trivial⟩)
    count start t hStart hStop hst
  exact ⟨u,pc,d,hCall,hEnd⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
