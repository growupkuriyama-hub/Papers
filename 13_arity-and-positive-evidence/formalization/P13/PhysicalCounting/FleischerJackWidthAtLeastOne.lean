import P13.PhysicalCounting.DiagnosticWidthBank
import P13.PhysicalCounting.FleischerJackSourceShapeValues
import P13.PhysicalConditionalCall

/-! The exact source encoding needs a one-bit state cell even when the
state index bit-length is zero. Normalize the counted width by copying
one into the width column only on a real zero-test return. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

private def copyAtRowDriver {C : ℕ} (src dst : Fin C) : Driver C 2 1 where
  entry := 0
  cmd _ := ⟨.copy,src,dst,false⟩
  branch p _ _ _ := if p=0 then .next 1 .stay else .accept

private def copyAtRow {C : ℕ} (src dst : Fin C) : AlignedRoutine :=
  ⟨_,drive (copyAtRowDriver src dst),nodeExit (fun p => p==1)⟩

private theorem copy_at_row_first {C N : ℕ} (src dst : Fin C) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t b=marker) (hR : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (copyAtRow src dst) x i (b+1) (b+1+C*ws.length) (4*(C*ws.length)+3) t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      column dst out=column src ws ∧ (∀ k,k≠dst → column k out=column k ws) ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker := by
  let D := copyAtRowDriver src dst
  let Q := evaluate .copy src dst false ws
  have hPath : Until D x (fun p => p==1) ⟨0,i,ws⟩ [0] ⟨1,i,Q.2⟩ :=
    .more rfl rfl (.done rfl)
  obtain ⟨as,u,hTime,hSpace,hExit,hRows,hFrame⟩ := hPath.replay b t hl hR hr
  change ∀ p,p≤b ∨ b+C*ws.length<p → u p=t p at hFrame
  let pc := drivePC (C:=C) (1 : Fin 2) ((D.cmd 1).macro (c:=1)).initial
  have hStart : driveStart D 0 i (b+1) t=alignedAt (copyAtRow src dst).code.initial i (b+1) t := rfl
  have hEnd : driveStart D 1 i (b+1) u=alignedAt pc i (b+1) u := rfl
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] at hTime
  change as.length≤4*(C*ws.length)+3 at hTime
  refine ⟨u,Q.2,⟨⟨pc,as,hTime,?_,?_⟩⟩,hRows,eval_length ..,
    copy_destination _ _ _ _,(fun k hk => other_column .copy src dst k false ws hk),?_,?_⟩
  · rwa [←hStart]
  · rwa [←hStart,←hEnd]
  · exact (hFrame b (.inl le_rfl)).trans hl
  · exact (hFrame _ (.inr (by omega))).trans hr

def sourceWidthFloorPlan : List (RegisterTest 128) := [(widthLo,initZero,true)]

def sourceWidthFloorAtRow : AlignedRoutine :=
  conditionalCall initZero sourceWidthFloorPlan (copyAtRow sourceFlagUnit widthLo) AlignedRoutine.skip

theorem source_width_floor_at_row_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hz : bankNumbers ws initZero=0) (hone : bankNumbers ws sourceFlagUnit=1) :
    let cap := b+1+128*ws.length
    ∃ u out, AlignedRun sourceWidthFloorAtRow x i (b+1) cap (2*(4*(128*ws.length)+3)+1) t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      bankNumbers out widthLo=max 1 (bankNumbers ws widthLo) ∧
      (∀ k,k≠widthLo → column k out=column k ws) ∧ u b=marker ∧ u cap=marker := by
  let cap := b+1+128*ws.length
  let post : (ℕ→Symbol)→Prop := fun u =>
    ∃ out, Rows u (b+1) out ∧ out.length=ws.length ∧
      bankNumbers out widthLo=max 1 (bankNumbers ws widthLo) ∧
      (∀ k,k≠widthLo → column k out=column k ws) ∧ u b=marker ∧ u cap=marker
  have hSel : sourceWidthFloorPlan.all (registerTest ws)=decide (bankNumbers ws widthLo=0) := by
    simp [sourceWidthFloorPlan,registerTest,←show bankNumbers ws initZero=value (column initZero ws) from rfl,
      ←show bankNumbers ws widthLo=value (column widthLo ws) from rfl,hz]
  obtain ⟨u,hRun,hPost⟩ := conditional_guard_call initZero sourceWidthFloorPlan
    (copyAtRow sourceFlagUnit widthLo) AlignedRoutine.skip x i b t ws post hl hRows hr (by
      intro v hData hFrame
      have hl' : v b=marker := (hFrame b (.inl le_rfl)).trans hl
      have hr' : v cap=marker := (hFrame cap (.inr (by dsimp [cap]; omega))).trans hr
      rw [hSel]
      by_cases h : bankNumbers ws widthLo=0
      · simp only [h,decide_true,selectedRoutine]
        obtain ⟨z,out,hC,hR,hLen,hV,hK,hL,hR'⟩ :=
          copy_at_row_first sourceFlagUnit widthLo x i b v ws hl' hData hr'
        have he : bankNumbers out widthLo=max 1 (bankNumbers ws widthLo) := by
          change value (column widthLo out)=_
          rw [hV,h]
          exact hone
        exact ⟨z,hC,out,hR,hLen,he,hK,hL,hR'⟩
      · simp only [h,decide_false,selectedRoutine]
        obtain ⟨pc,as,hLen,hB,hE⟩ := (aligned_skip x i (b+1) cap (by dsimp [cap]; omega) v).trace
        have hSkip : AlignedRun AlignedRoutine.skip x i (b+1) cap (4*(128*ws.length)+3) v v :=
          ⟨⟨pc,as,by omega,hB,hE⟩⟩
        exact ⟨v,hSkip,ws,hData,rfl,(max_eq_right (by omega)).symm,fun _ _ => rfl,hl',hr'⟩)
  obtain ⟨out,hData,hLen,hVal,hKeep,hL,hR⟩ := hPost
  have hTime : sourceWidthFloorPlan.length*(4*(128*ws.length)+3)+1+(4*(128*ws.length)+3)=
      2*(4*(128*ws.length)+3)+1 := by simp [sourceWidthFloorPlan,Nat.two_mul]; omega
  exact ⟨u,out,hTime ▸ hRun,hData,hLen,hVal,hKeep,hL,hR⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
