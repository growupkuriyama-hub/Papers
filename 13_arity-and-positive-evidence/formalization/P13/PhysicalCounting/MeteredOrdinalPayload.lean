import P13.PhysicalWriterLoop
import P13.PhysicalCounting.FleischerJackPayloadLoop

/-! A capped physical streaming loop independent of the sizes of its
component controllers. It consumes a first-return contract, not an
implementation, and never reads or stores its output history. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.WriteOnlyOutput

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
  induction count generalizing start t with
  | zero =>
    have hEq : start+1=limit := by omega
    obtain ⟨u,pc,debit,hC,_,hDone,hNext,hB⟩ := one start t hStart (by omega) hst
    have hd : atExit done (alignedAt pc ih wh u)=true := by
      change done pc=true
      simp [hDone,hEq]
    exact ⟨u,pc,debit,WriterCall.loop_finish (again:=again) hC hd,hEq ▸ hNext,by simp; omega⟩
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
    refine ⟨u,pcB,da+db+1, WriterCall.loop_more 0 hA ha hd hB',hStable,?_⟩
    rw [Nat.succ_mul (count+1)]
    omega

end P13.Diagnostics.Indexed.PhysicalAdapter
