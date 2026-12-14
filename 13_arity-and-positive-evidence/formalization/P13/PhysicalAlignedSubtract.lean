import P13.PhysicalDivisionSchedule

/-! An aligned, polynomial-sized binary subtraction call. On a
nonnegative result it changes just its destination, preserves both
heads at return, and never leaves the prepared bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def subDriver {C : ℕ} (a d : Fin C) : Driver C 2 1 where
  cmd _ := ⟨.subtract,a,d,false⟩
  entry := 0
  branch p _ _ _ := if p=0 then .next 1 .stay else .accept

def subDone (p : Fin 2) : Bool := p==1

def alignedSubtract {C : ℕ} (a d : Fin C) : AlignedRoutine :=
  ⟨2*Wide.size C,drive (subDriver a d),nodeExit subDone⟩

theorem aligned_subtract_first {C n : ℕ} (a d : Fin C) (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hOrd : value (column a ws)≤value (column d ws))
    (hl : t b=marker) (hR : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (alignedSubtract a d) x i (b+1) (b+1+C*ws.length) (4*(C*ws.length)+3) t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column d out)=value (column d ws)-value (column a ws) ∧
      (∀ k,k≠d → column k out=column k ws) ∧ u b=marker ∧ u (b+1+C*ws.length)=marker := by
  let D := subDriver a d
  let Q := evaluate .subtract a d false ws
  have hx := subtract_value a d false ws
  change value (column d Q.2)+value (column a ws)+Register.bit false=
    value (column d ws)+2^ws.length*Register.bit Q.1 at hx
  have hv : value (column d Q.2)<2^ws.length := by
    simpa only [Q,eval_length] using column_value_fits d Q.2
  have hNo : Q.1=false := by
    cases hh : Q.1
    · rfl
    · simp only [hh,Register.bit,Bool.false_eq_true,if_false,if_true,Nat.add_zero,Nat.mul_one] at hx
      omega
  have hVal : value (column d Q.2)=value (column d ws)-value (column a ws) := by
    simp only [hNo,Register.bit,Bool.false_eq_true,if_false,Nat.add_zero,Nat.mul_zero] at hx
    omega
  have hPath : Until D x subDone ⟨0,i,ws⟩ [0] ⟨1,i,Q.2⟩ := by
    refine .more rfl ?_ (.done rfl)
    rfl
  obtain ⟨as,u,hTime,hSpace,hExit,hRows,hFrame⟩ := hPath.replay b t hl hR hr
  change (∀ p,p≤b ∨ b+C*ws.length<p → u p=t p) at hFrame
  let pc := drivePC (C:=C) (1 : Fin 2) ((D.cmd 1).macro (c:=1)).initial
  have hStart : driveStart D 0 i (b+1) t=alignedAt (alignedSubtract a d).code.initial i (b+1) t := rfl
  have hEnd : driveStart D 1 i (b+1) u=alignedAt pc i (b+1) u := rfl
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] at hTime
  refine ⟨u,Q.2,⟨⟨pc,as,hTime,?_,?_⟩⟩,hRows,eval_length ..,hVal,
    (fun k hk => other_column .subtract a d k false ws hk),?_,?_⟩
  · rwa [←hStart]
  · rwa [←hStart,←hEnd]
  · exact (hFrame b (.inl le_rfl)).trans hl
  · exact (hFrame _ (.inr (by omega))).trans hr

end P13.Diagnostics.Indexed.PhysicalAdapter
