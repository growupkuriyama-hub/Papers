import P11.TwoTrackLayerStep

/-! The full physical layer loop must stop at depth N-1. A scratch
copy of the dimension is decremented and compared with the live
depth, leaving the prior count and source unchanged. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)

def compareDepth : Wide.Command slots := ⟨.compare,depthSlot,indexSlot,false⟩
def layerGuardDriver : Wide.Driver slots 5 1 where
  entry := 0
  cmd p := if p=0 then ⟨.copy,ev dim,indexSlot,false⟩
    else if p=1 then decrementIndex else compareDepth
  branch p f _ _ :=
    if p=2 then .next (if f then 4 else 3) .stay else .next (p+1) .stay

def layerGuardDone (p : Fin 5) : Bool := p==3 || p==4
abbrev layerGuardSize := 5*Wide.size slots
def layerGuard : Source layerGuardSize 2 := singleChoice (Wide.drive layerGuardDriver) 2
def layerGuardExit : Fin layerGuardSize → Bool := Wide.nodeExit layerGuardDone

def guardStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config layerGuardSize n :=
  Wide.driveStart layerGuardDriver 0 i (2*(b+1)) t
def guardEnd {n : ℕ} (stop : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config layerGuardSize n :=
  Wide.driveStart layerGuardDriver (if stop then 3 else 4) i (2*(b+1)) t

def layerLimitRows (xs : List (Row slots)) : List (Row slots) :=
  (decrementIndex.effect (refillIndex xs)).2

@[simp] theorem limit_width (xs : List (Row slots)) : (layerLimitRows xs).length=xs.length := by
  simp [layerLimitRows,refillIndex,Wide.Command.effect]

theorem limit_frame (xs : List (Row slots)) (p : Fin slots) (hp : p≠indexSlot) :
    column p (layerLimitRows xs)=column p xs := by
  unfold layerLimitRows
  rw [show column p (decrementIndex.effect (refillIndex xs)).2=column p (refillIndex xs) from
    Wide.other_column _ _ _ _ _ _ hp,refillIndex,Wide.other_column _ _ _ _ _ _ hp]

private theorem limit_value (xs : List (Row slots)) (N : ℕ) (hN : 0<N)
    (hz : value (column (ev zero) xs)=0) (hdim : value (column (ev dim) xs)=N) :
    value (column indexSlot (layerLimitRows xs))=N-1 := by
  have hv : value (column indexSlot (refillIndex xs))=N := by
    rw [refillIndex,Wide.copy_destination,hdim]
  have hzero : value (column (ev zero) (refillIndex xs))=0 := by
    rw [refillIndex,Wide.other_column _ _ _ _ _ _ (by decide : ev zero≠indexSlot),hz]
  have hf : (decrementIndex.effect (refillIndex xs)).1=false := by
    have hh : (decrementIndex.effect (refillIndex xs)).1≠true :=
      fun h => by have hh := (index_zero_iff _ hzero).mp h; omega
    simpa using hh
  have h := index_decrement (refillIndex xs) hzero hf
  unfold layerLimitRows
  omega

def guardRows (xs : List (Row slots)) : List (Row slots) := (compareDepth.effect (layerLimitRows xs)).2
def guardFlag (xs : List (Row slots)) : Bool := !(compareDepth.effect (layerLimitRows xs)).1

@[simp] theorem guard_rows_width (xs : List (Row slots)) : (guardRows xs).length=xs.length := by
  simp [guardRows,Wide.Command.effect]

theorem guard_frame (xs : List (Row slots)) (p : Fin slots) (h : p≠indexSlot) :
    column p (guardRows xs)=column p xs := by
  exact (Wide.other_column .compare depthSlot indexSlot p false _ h).trans (limit_frame xs p h)

private theorem equal_value_bits (xs ys : List Bool) (hl : xs.length=ys.length)
    (hv : value xs=value ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hm : xs.length=ys.length := by simpa using hl
      cases x <;> cases y <;>
        simp only [value,if_false,if_true,Bool.false_eq_true,Nat.zero_add] at hv
      · rw [ih ys hm (by omega)]
      · omega
      · omega
      · rw [ih ys hm (by omega)]

theorem guard_flag_exact {N b W : ℕ} (B : Bank N b W) (hN : 0<N) :
    guardFlag B.rows=true ↔ value (column depthSlot B.rows)=N-1 := by
  unfold guardFlag
  have he : (compareDepth.effect (layerLimitRows B.rows)).1=false ↔
      column depthSlot (layerLimitRows B.rows)=column indexSlot (layerLimitRows B.rows) := by
    change (Wide.evaluate .compare depthSlot indexSlot false (layerLimitRows B.rows)).1=false ↔ _
    rw [Wide.compare_flag]; simp
  have hval : column depthSlot (layerLimitRows B.rows)=column indexSlot (layerLimitRows B.rows) ↔
      value (column depthSlot (layerLimitRows B.rows))=value (column indexSlot (layerLimitRows B.rows)) :=
    ⟨congrArg value,equal_value_bits _ _ (by simp [column])⟩
  have hh (b : Bool) : ((!b)=true) ↔ b=false := by cases b <;> decide
  rw [hh,he,hval,limit_frame _ _ (by decide),limit_value _ N hN B.zeroed B.dimension]

private theorem guard_raw {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ → Symbol) (xs : List (Row slots))
    (hl : t j=marker) (hw : Rows t (j+1) xs) (hr : t (j+1+slots*xs.length)=marker) :
    ∃ w u, w.length≤3*(4*(slots*xs.length)+3) ∧
      FirstExit (Wide.drive layerGuardDriver) inp layerGuardExit
        (Wide.driveStart layerGuardDriver 0 i (j+1) t) w
        (Wide.driveStart layerGuardDriver (if guardFlag xs then 3 else 4) i (j+1) u) ∧
      BoundedTrace (Wide.drive layerGuardDriver) inp (j+1+slots*xs.length)
        (Wide.driveStart layerGuardDriver 0 i (j+1) t) w ∧
      Rows u (j+1) (guardRows xs) ∧
      (∀ p, p≤j ∨ j+slots*xs.length<p → u p=t p) := by
  have h0 : Wide.nextLive layerGuardDriver inp ⟨0,i,xs⟩ 0=some ⟨1,i,refillIndex xs⟩ := rfl
  have h1 : Wide.nextLive layerGuardDriver inp ⟨1,i,refillIndex xs⟩ 0=some ⟨2,i,layerLimitRows xs⟩ := rfl
  have h2 : Wide.nextLive layerGuardDriver inp ⟨2,i,layerLimitRows xs⟩ 0=
      some ⟨if guardFlag xs then 3 else 4,i,guardRows xs⟩ := by
    unfold guardRows guardFlag
    cases hf : (compareDepth.effect (layerLimitRows xs)).1 <;>
      simp [Wide.nextLive,layerGuardDriver,move,hf]
  have hd : layerGuardDone (if guardFlag xs then 3 else 4)=true := by
    cases guardFlag xs <;> decide
  have hu : Wide.Until layerGuardDriver inp layerGuardDone ⟨0,i,xs⟩ [0,0,0]
      ⟨if guardFlag xs then 3 else 4,i,guardRows xs⟩ :=
    .more rfl h0 (.more rfl h1 (.more rfl h2 (.done hd)))
  obtain ⟨w,u,hl',hs,hf,hrows,hframe⟩ := hu.replay j t hl hw hr
  exact ⟨w,u,hl',hf,hs,hrows,hframe⟩

theorem guard_replay {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W) (hN : 0<N) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤3*(4*(slots*W)+3) ∧
      FirstExit layerGuard inp layerGuardExit (guardStart i b B.tape) w
        (guardEnd (guardFlag B.rows) i b V.tape) ∧
      BoundedTrace layerGuard inp (2*(b+1+C*W)) (guardStart i b B.tape) w ∧
      (guardFlag B.rows=true ↔ value (column depthSlot B.rows)=N-1) ∧
      (∀ p, p≠indexSlot → column p V.rows=column p B.rows) := by
  have hpos : 2*b+1+1=2*(b+1) := by omega
  have hend (U : ℕ) : 2*b+1+1+slots*U=2*(b+1+C*U) := by
    change 2*b+1+1+(2*C)*U=2*(b+1+C*U)
    ring
  obtain ⟨w,u,hl,hf,hs,hw,ho⟩ := guard_raw inp i (2*b+1) B.tape B.rows
    B.leftPartner (by rw [hpos]; exact B.layout) (by rw [hend]; exact B.right)
  rw [hend,B.width,hpos] at hs
  rw [hpos] at hf hw
  rw [B.width] at hl
  obtain ⟨hf',hs'⟩ := hf.singleChoice hs (0 : Fin 2)
  let V : Bank N b W := by
    refine ⟨u,guardRows B.rows,(guard_rows_width _).trans B.width,?_,?_,hw,?_,?_,?_⟩
    · rw [ho _ (.inl (by omega))]; exact B.left
    · rw [ho _ (.inl le_rfl)]; exact B.leftPartner
    · rw [guard_rows_width,←hend,ho _ (.inr (by omega)),hend]; exact B.right
    · rw [guard_frame _ _ (by decide),B.zeroed]
    · rw [guard_frame _ _ (by decide),B.dimension]
  exact ⟨List.replicate w.length 0,V,by simpa using hl,hf',hs',guard_flag_exact B hN,guard_frame _⟩

theorem guard_first_return {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W) (hN : 0<N)
    {w : List (Fin 2)} {o : Config layerGuardSize n}
    (h : FirstExit layerGuard inp layerGuardExit (guardStart i b B.tape) w o) :
    ∃ V : Bank N b W, o=guardEnd (guardFlag B.rows) i b V.tape ∧
      (guardFlag B.rows=true ↔ value (column depthSlot B.rows)=N-1) ∧
      (∀ p, p≠indexSlot → column p V.rows=column p B.rows) := by
  obtain ⟨_,V,_,he,_,hb,hc⟩ := guard_replay inp i B hN
  exact ⟨V,h.same_result (fun s a d => by simp [layerGuard]) he,hb,hc⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
