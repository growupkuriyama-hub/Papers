import P11.TwoTrackCensusFrame

/-! Reinitialize only the three scratch columns before an inner
survey. The physical setup leaves the actual ordinal, previous
layer total and outer counter in their existing columns. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)

def refillIndex (xs : List (Row slots)) : List (Row slots) :=
  (Wide.evaluate .copy (ev dim) indexSlot false xs).2
def clearCount (xs : List (Row slots)) : List (Row slots) :=
  (Wide.evaluate .copy (ev zero) countSlot false (refillIndex xs)).2
def resetInner (xs : List (Row slots)) : List (Row slots) :=
  (Wide.evaluate .copy (ev zero) flagSlot false (clearCount xs)).2

@[simp] theorem reset_inner_width (xs : List (Row slots)) : (resetInner xs).length=xs.length := by
  simp [resetInner,clearCount,refillIndex]

theorem reset_inner_frame (xs : List (Row slots)) (p : Fin slots)
    (hi : p≠indexSlot) (hc : p≠countSlot) (hf : p≠flagSlot) :
    column p (resetInner xs)=column p xs := by
  rw [resetInner,Wide.other_column .copy (ev zero) _ p false _ hf,
    clearCount,Wide.other_column .copy (ev zero) _ p false _ hc,
    refillIndex,Wide.other_column .copy (ev dim) _ p false _ hi]

theorem reset_inner_values (xs : List (Row slots)) :
    column indexSlot (resetInner xs)=column (ev dim) xs ∧
    column countSlot (resetInner xs)=column (ev zero) xs ∧
    column flagSlot (resetInner xs)=column (ev zero) xs := by
  refine ⟨?_,?_,?_⟩
  · rw [resetInner,Wide.other_column .copy (ev zero) _ indexSlot false _ (by decide),
      clearCount,Wide.other_column .copy (ev zero) _ indexSlot false _ (by decide),
      refillIndex,Wide.copy_destination]
  · rw [resetInner,Wide.other_column .copy (ev zero) _ countSlot false _ (by decide),
      clearCount,Wide.copy_destination,
      refillIndex,Wide.other_column .copy (ev dim) _ (ev zero) false _ (by decide)]
  · rw [resetInner,Wide.copy_destination,clearCount,
      Wide.other_column .copy (ev zero) _ (ev zero) false _ (by decide),
      refillIndex,Wide.other_column .copy (ev dim) _ (ev zero) false _ (by decide)]

def resetInnerDriver : Wide.Driver slots 4 1 where
  entry := 0
  cmd p := if p=0 then ⟨.copy,ev dim,indexSlot,false⟩
    else if p=1 then ⟨.copy,ev zero,countSlot,false⟩
    else ⟨.copy,ev zero,flagSlot,false⟩
  branch p _ _ _ := .next (p+1) .stay

def resetExit (p : Fin 4) : Bool := p==3
def roundPrep : Source (4*Wide.size slots) 2 := singleChoice (Wide.drive resetInnerDriver) 2
def roundPrepExit : Fin (4*Wide.size slots) → Bool := Wide.nodeExit resetExit

def roundPrepStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config (4*Wide.size slots) n := Wide.driveStart resetInnerDriver 0 i (2*(b+1)) t

def roundPrepDone {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config (4*Wide.size slots) n := Wide.driveStart resetInnerDriver 3 i (2*(b+1)) t

private theorem reset_replay {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (j : ℕ)
    (t : ℕ → Symbol) (xs : List (Row slots)) (hl : t j=marker) (hw : Rows t (j+1) xs)
    (hr : t (j+1+slots*xs.length)=marker) :
    ∃ w u, w.length≤3*(4*(slots*xs.length)+3) ∧
      FirstExit (Wide.drive resetInnerDriver) inp (Wide.nodeExit resetExit)
        (Wide.driveStart resetInnerDriver 0 i (j+1) t) w (Wide.driveStart resetInnerDriver 3 i (j+1) u) ∧
      BoundedTrace (Wide.drive resetInnerDriver) inp (j+1+slots*xs.length)
        (Wide.driveStart resetInnerDriver 0 i (j+1) t) w ∧ Rows u (j+1) (resetInner xs) ∧
      (∀ p, p≤j ∨ j+slots*xs.length<p → u p=t p) := by
  have h0 : Wide.nextLive resetInnerDriver inp ⟨0,i,xs⟩ 0=some ⟨1,i,refillIndex xs⟩ := rfl
  have h1 : Wide.nextLive resetInnerDriver inp ⟨1,i,refillIndex xs⟩ 0=some ⟨2,i,clearCount xs⟩ := rfl
  have h2 : Wide.nextLive resetInnerDriver inp ⟨2,i,clearCount xs⟩ 0=some ⟨3,i,resetInner xs⟩ := rfl
  have hv : Wide.Until resetInnerDriver inp resetExit ⟨0,i,xs⟩ [0,0,0] ⟨3,i,resetInner xs⟩ :=
    .more rfl h0 (.more rfl h1 (.more rfl h2 (.done rfl)))
  obtain ⟨w,u,hl',hs,he,hrows,hframe⟩ := hv.replay j t hl hw hr
  exact ⟨w,u,hl',he,hs,hrows,hframe⟩

theorem round_prepare_replay {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤3*(4*(slots*W)+3) ∧
      FirstExit roundPrep inp roundPrepExit (roundPrepStart i b B.tape) w (roundPrepDone i b V.tape) ∧
      BoundedTrace roundPrep inp (2*(b+1+C*W)) (roundPrepStart i b B.tape) w ∧
      value (column indexSlot V.rows)=N ∧ value (column countSlot V.rows)=0 ∧ V.found=false ∧
      Protected B V := by
  have hpos : 2*b+1+1=2*(b+1) := by omega
  have hend (U : ℕ) : 2*b+1+1+slots*U=2*(b+1+C*U) := by
    change 2*b+1+1+(2*C)*U=2*(b+1+C*U)
    ring
  obtain ⟨w,u,hl,hf,hs,hw,ho⟩ :=
    reset_replay inp i (2*b+1) B.tape B.rows B.leftPartner (by rw [hpos]; exact B.layout)
      (by rw [hend]; exact B.right)
  rw [hend,B.width,hpos] at hs
  rw [hpos] at hf hw
  rw [B.width] at hl
  obtain ⟨hf',hs'⟩ := hf.singleChoice hs (0 : Fin 2)
  let xs := resetInner B.rows
  have hW : xs.length=W := (reset_inner_width _).trans B.width
  have hf (p : Fin slots) (hi : p≠indexSlot) (hc : p≠countSlot) (hf : p≠flagSlot) :
      column p xs=column p B.rows := reset_inner_frame _ p hi hc hf
  let V : Bank N b W := by
    refine ⟨u,xs,hW,?_,?_,hw,?_,?_,?_⟩
    · rw [ho _ (.inl (by omega))]; exact B.left
    · rw [ho _ (.inl le_rfl)]; exact B.leftPartner
    · rw [reset_inner_width,←hend]
      rw [ho _ (.inr (by omega)),hend]
      exact B.right
    · rw [hf _ (by decide) (by decide) (by decide),B.zeroed]
    · rw [hf _ (by decide) (by decide) (by decide),B.dimension]
  obtain ⟨ha,hc,hb⟩ := reset_inner_values B.rows
  refine ⟨List.replicate w.length 0,V,by simpa using hl,hf',hs',?_,?_,?_,fun p hi hc hf _ =>
    reset_inner_frame _ p hi hc hf⟩
  · exact (congrArg value ha).trans B.dimension
  · exact (congrArg value hc).trans B.zeroed
  · have ht := (congrArg value hb).trans B.zeroed
    change decide (0<value (column flagSlot xs))=false
    rw [ht]
    rfl

theorem round_prepare_first_return {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W)
    {w : List (Fin 2)} {o : Config (4*Wide.size slots) n}
    (h : FirstExit roundPrep inp roundPrepExit (roundPrepStart i b B.tape) w o) :
    ∃ V : Bank N b W, o=roundPrepDone i b V.tape ∧
      value (column indexSlot V.rows)=N ∧ value (column countSlot V.rows)=0 ∧ V.found=false ∧ Protected B V := by
  obtain ⟨_,V,_,h',_,hv,hc,hf,hp⟩ := round_prepare_replay inp i B
  exact ⟨V,h.same_result (fun s a d => by simp [roundPrep]) h',hv,hc,hf,hp⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
