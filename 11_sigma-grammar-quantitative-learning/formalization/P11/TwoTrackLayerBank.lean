import P11.TwoTrackRoundExact

/-! Physical setup and commit for a complete outer layer. The setup
loads the full query range and clears the next count. After a
certified round, commit moves that count to the prior column and
advances depth. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)

def layerFirst (commit : Bool) : Wide.Command slots := if commit then transferRound else refillQuery
def layerSecond (commit : Bool) : Wide.Command slots := if commit then incrementDepth else resetRound

def layerRows (f : Bool) (xs : List (Row slots)) : List (Row slots) :=
  ((layerSecond f).effect ((layerFirst f).effect xs).2).2

@[simp] theorem layer_rows_width (f : Bool) (xs : List (Row slots)) :
    (layerRows f xs).length=xs.length := by simp [layerRows,Wide.Command.effect]

theorem layer_frame (f : Bool) (xs : List (Row slots)) (p : Fin slots)
    (h₁ : p≠(layerFirst f).dst) (h₂ : p≠(layerSecond f).dst) :
    column p (layerRows f xs)=column p xs := by
  unfold layerRows
  rw [show column p ((layerSecond f).effect ((layerFirst f).effect xs).2).2 =
      column p ((layerFirst f).effect xs).2 from Wide.other_column _ _ _ _ _ _ h₂,
    show column p ((layerFirst f).effect xs).2=column p xs from Wide.other_column _ _ _ _ _ _ h₁]

def layerBankDriver (f : Bool) : Wide.Driver slots 3 1 where
  entry := 0
  cmd p := if p=0 then layerFirst f else layerSecond f
  branch p _ _ _ := .next (p+1) .stay

def layerBankExit (p : Fin 3) : Bool := p==2

abbrev layerBankSize := 3*Wide.size slots
def layerBankCommand (f : Bool) : Source layerBankSize 2 := singleChoice (Wide.drive (layerBankDriver f)) 2
def layerExit : Fin layerBankSize → Bool := Wide.nodeExit layerBankExit

def layerEntry {n : ℕ} (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config layerBankSize n :=
  Wide.driveStart (layerBankDriver f) 0 i (2*(b+1)) t

def layerDone {n : ℕ} (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config layerBankSize n :=
  Wide.driveStart (layerBankDriver f) 2 i (2*(b+1)) t

private theorem layer_replay_raw {n : ℕ} (f : Bool) (inp : Fin n → Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ → Symbol) (xs : List (Row slots))
    (hl : t j=marker) (hw : Rows t (j+1) xs) (hr : t (j+1+slots*xs.length)=marker) :
    ∃ w u, w.length≤2*(4*(slots*xs.length)+3) ∧
      FirstExit (Wide.drive (layerBankDriver f)) inp layerExit
        (Wide.driveStart (layerBankDriver f) 0 i (j+1) t) w
        (Wide.driveStart (layerBankDriver f) 2 i (j+1) u) ∧
      BoundedTrace (Wide.drive (layerBankDriver f)) inp (j+1+slots*xs.length)
        (Wide.driveStart (layerBankDriver f) 0 i (j+1) t) w ∧
      Rows u (j+1) (layerRows f xs) ∧
      (∀ p, p≤j ∨ j+slots*xs.length<p → u p=t p) := by
  have h0 : Wide.nextLive (layerBankDriver f) inp ⟨0,i,xs⟩ 0=some ⟨1,i,((layerFirst f).effect xs).2⟩ := rfl
  have h1 : Wide.nextLive (layerBankDriver f) inp ⟨1,i,((layerFirst f).effect xs).2⟩ 0=
      some ⟨2,i,layerRows f xs⟩ := rfl
  have hv : Wide.Until (layerBankDriver f) inp layerBankExit ⟨0,i,xs⟩ [0,0] ⟨2,i,layerRows f xs⟩ :=
    .more rfl h0 (.more rfl h1 (.done rfl))
  obtain ⟨w,u,hw',hs,he,hrows,hframe⟩ := hv.replay j t hl hw hr
  exact ⟨w,u,hw',he,hs,hrows,hframe⟩

theorem layer_bank_replay {n N b W : ℕ} (f : Bool) (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤2*(4*(slots*W)+3) ∧
      FirstExit (layerBankCommand f) inp layerExit (layerEntry f i b B.tape) w (layerDone f i b V.tape) ∧
      BoundedTrace (layerBankCommand f) inp (2*(b+1+C*W)) (layerEntry f i b B.tape) w ∧
      V.rows=layerRows f B.rows := by
  have hpos : 2*b+1+1=2*(b+1) := by omega
  have hend (U : ℕ) : 2*b+1+1+slots*U=2*(b+1+C*U) := by
    change 2*b+1+1+(2*C)*U=2*(b+1+C*U)
    ring
  obtain ⟨w,u,hl,hf,hs,hw,ho⟩ := layer_replay_raw f inp i (2*b+1) B.tape B.rows
    B.leftPartner (by rw [hpos]; exact B.layout) (by rw [hend]; exact B.right)
  rw [hend,B.width,hpos] at hs
  rw [hpos] at hf hw
  rw [B.width] at hl
  obtain ⟨hf',hs'⟩ := hf.singleChoice hs (0 : Fin 2)
  have hf (p : Fin slots) (h₁ : p≠(layerFirst f).dst) (h₂ : p≠(layerSecond f).dst) :
      column p (layerRows f B.rows)=column p B.rows := layer_frame f _ p h₁ h₂
  let V : Bank N b W := by
    refine ⟨u,layerRows f B.rows,(layer_rows_width _ _).trans B.width,?_,?_,hw,?_,?_,?_⟩
    · rw [ho _ (.inl (by omega))]; exact B.left
    · rw [ho _ (.inl le_rfl)]; exact B.leftPartner
    · rw [layer_rows_width,←hend,ho _ (.inr (by omega)),hend]; exact B.right
    · rw [hf _ (by cases f <;> decide) (by cases f <;> decide),B.zeroed]
    · rw [hf _ (by cases f <;> decide) (by cases f <;> decide),B.dimension]
  exact ⟨List.replicate w.length 0,V,by simpa using hl,hf',hs',rfl⟩

theorem layer_bank_first_return {n N b W : ℕ} (f : Bool) (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) {w : List (Fin 2)} {o : Config layerBankSize n}
    (h : FirstExit (layerBankCommand f) inp layerExit (layerEntry f i b B.tape) w o) :
    ∃ V : Bank N b W, o=layerDone f i b V.tape ∧ V.rows=layerRows f B.rows := by
  obtain ⟨w',V,_,he,_,hr⟩ := layer_bank_replay f inp i B
  exact ⟨V,h.same_result (fun s a d => by simp [layerBankCommand]) he,hr⟩

theorem prepared_round_fields {N b W : ℕ} (B V : Bank N b W)
    (hr : V.rows=layerRows false B.rows) :
    Round.queryValue V=N ∧ Round.roundValue V=0 ∧ Round.Keeps B V := by
  have hK : Round.Keeps B V := by
    refine ⟨?_,?_,?_⟩ <;> rw [hr] <;> exact layer_frame false _ _ (by decide) (by decide)
  refine ⟨?_,?_,hK⟩
  · unfold Round.queryValue
    rw [hr,show layerRows false B.rows=((resetRound.effect (refillQuery.effect B.rows).2).2) from rfl]
    rw [show column querySlot (resetRound.effect (refillQuery.effect B.rows).2).2 =
        column querySlot (refillQuery.effect B.rows).2 from
      Wide.other_column _ _ _ _ _ _ (by decide),initial_queries,B.dimension]
  · unfold Round.roundValue
    rw [hr,show layerRows false B.rows=((resetRound.effect (refillQuery.effect B.rows).2).2) from rfl,clear_round]
    rw [show column (ev zero) (refillQuery.effect B.rows).2=column (ev zero) B.rows from
      Wide.other_column _ _ _ _ _ _ (by decide),B.zeroed]

theorem committed_round_fields {N b W : ℕ} (B V : Bank N b W)
    (hr : V.rows=layerRows true B.rows) (hfit : value (column depthSlot B.rows)+1<2^W) :
    value (column depthSlot V.rows)=value (column depthSlot B.rows)+1 ∧
      value (column priorSlot V.rows)=Round.roundValue B ∧
      column sourceSlot V.rows=column sourceSlot B.rows := by
  have hz : column (ev zero) (transferRound.effect B.rows).2=column (ev zero) B.rows :=
    Wide.other_column _ _ _ _ _ _ (by decide)
  have hd : column depthSlot (transferRound.effect B.rows).2=column depthSlot B.rows :=
    Wide.other_column _ _ _ _ _ _ (by decide)
  have hlen : (transferRound.effect B.rows).2.length=W := (Wide.eval_length ..).trans B.width
  have hh := (depth_increment (transferRound.effect B.rows).2
    (by rw [hz,B.zeroed]) (by rw [hd,hlen]; exact hfit)).2
  refine ⟨?_,?_,?_⟩
  · rw [hr]
    change value (column depthSlot (incrementDepth.effect (transferRound.effect B.rows).2).2)=_
    rwa [hd] at hh
  · rw [hr]
    change value (column priorSlot (incrementDepth.effect (transferRound.effect B.rows).2).2)=_
    rw [show column priorSlot (incrementDepth.effect (transferRound.effect B.rows).2).2 =
        column priorSlot (transferRound.effect B.rows).2 from Wide.other_column _ _ _ _ _ _ (by decide),
      transfer_prior]
    rfl
  · rw [hr]
    exact layer_frame true _ _ (by decide) (by decide)

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
