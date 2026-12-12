import P11.TwoTrackPackWriteKeepIndex
import P11.TwoTrackMoveBothAddresses

/-! Apply a known nonhalting source instruction to prepared physical
registers. Forbidden moves are flagged even though scratch registers
may already have changed; the successor branch may only use both
valid flags. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open Counter (value)
open Wide (column)

structure LiveUpdateLayout where
  tape : AddressedPatch
  heads : TwoHeadSlots
  state : Fin slots
  hWork : ∀ p, heads.workIndex≠tape.patch.col p
  hInput : ∀ p, heads.inputIndex≠tape.patch.col p
  hInLimit : ∀ p, heads.inputLimit≠tape.patch.col p
  hWorkLimit : ∀ p, heads.workLimit≠tape.patch.col p
  stateZero : ev zero≠state
  stateDim : ev dim≠state
  stateInput : heads.inputIndex≠state
  stateWork : heads.workIndex≠state
  stateInputLim : heads.inputLimit≠state
  stateWorkLim : heads.workLimit≠state
  stateTape : tape.patch.target≠state

def LiveUpdateLayout.stable (s : LiveUpdateLayout) : StableAddress s.tape :=
  ⟨s.heads.workIndex,s.hWork⟩

abbrev liveTailSize (v : ℕ) := constantAddressSize v+bothMovesSize
abbrev liveUpdateSize (v : ℕ) := stablePatchSize+liveTailSize v

def constAddressStop (v : ℕ) : Fin (constantAddressSize v) → Bool :=
  Wide.nodeExit constAddressExit

def liveUpdateTail (s : LiveUpdateLayout) (v : ℕ) (di dw : Direction) :
    Source (liveTailSize v) 2 :=
  let N := bothMoves s.heads di dw
  link (constAddressCommand v s.state) N (constAddressStop v) (fun _ => N.initial)

def liveUpdate (s : LiveUpdateLayout) (v : ℕ) (b : Bool) (di dw : Direction) :
    Source (liveUpdateSize v) 2 :=
  let N := liveUpdateTail s v di dw
  link (stablePatchCommand s.tape s.stable b) N stablePatchExit (fun _ => N.initial)

def liveUpdateExit {v : ℕ} : Fin (liveUpdateSize v) → Bool :=
  rightExit (q:=stablePatchSize) (rightExit (q:=constantAddressSize v) bothMovesExit)

def liveUpdateStart {n v : ℕ} (s : LiveUpdateLayout) (i : Fin (n+2))
    (base : ℕ) (t : ℕ → Symbol) : Config (liveUpdateSize v) n :=
  mapConfig (leftPC (r:=liveTailSize v)) (stablePatchStart s.tape s.stable i base t)

def liveUpdateDone {n v : ℕ} (s : LiveUpdateLayout) (dw : Direction) (fi fj : Bool)
    (i : Fin (n+2)) (base : ℕ) (t : ℕ → Symbol) : Config (liveUpdateSize v) n :=
  mapConfig (rightPC (q:=stablePatchSize)) (mapConfig (rightPC (q:=constantAddressSize v)) (bothMovesDone s.heads dw fi fj i base t))

private theorem driveStart_at_entry {C K c n : ℕ} (D : Wide.Driver C K c)
    (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    Wide.driveStart D D.entry i j t=some (some ((Wide.drive D).initial,i,j,t)) := rfl

private theorem driveStart_live {C K c n : ℕ} (D : Wide.Driver C K c)
    (p : Fin K) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    ∃ pc, Wide.driveStart D p i j t=some (some (pc,i,j,t)) := ⟨_,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000 in
theorem live_instruction_replay {n k N base W : ℕ} (s : LiveUpdateLayout)
    (v : ℕ) (b : Bool) (di dw : Direction) (inp : Fin n → Bool)
    (head i : Fin (n+2)) (j : Fin k) (x : Fin (2^k)) (B : Bank N base W)
    (hFit : v<2^W) (hW : k≤W)
    (hWidth : value (column s.tape.width B.rows)=W-1)
    (hWord : value (column s.tape.patch.target B.rows)=x.val)
    (hI : value (column s.heads.inputIndex B.rows)=i.val)
    (hJ : value (column s.heads.workIndex B.rows)=j.val)
    (hIL : value (column s.heads.inputLimit B.rows)=n+1)
    (hJL : value (column s.heads.workLimit B.rows)=k-1) :
    ∃ (w : List (Fin 2)) (V : Bank N base W),
      w.length≤(2*W+v+14)*(4*(slots*W)+3)+4 ∧
      FirstExit (liveUpdate s v b di dw) inp (liveUpdateExit (v:=v)) (liveUpdateStart (v:=v) s head base B.tape) w
        (liveUpdateDone (v:=v) s dw (move di i).isSome (move dw j).isSome head base V.tape) ∧
      BoundedTrace (liveUpdate s v b di dw) inp (2*(base+1+C*W)) (liveUpdateStart (v:=v) s head base B.tape) w ∧
      value (column s.state V.rows)=v ∧
      value (column s.tape.patch.target V.rows)=(packedWrite x j b).val ∧
      value (column s.heads.inputIndex V.rows)=((move di i).map Fin.val).getD i.val ∧
      value (column s.heads.workIndex V.rows)=((move dw j).map Fin.val).getD j.val ∧
      ∀ p, p≠s.state → p≠s.heads.inputIndex → p≠s.heads.workIndex →
        (∀ d, p≠s.tape.patch.col d) → column p V.rows=column p B.rows := by
  obtain ⟨as,D,ha,hD,hDB,hDV,hDF⟩ := stable_patch_replay s.tape s.stable b inp head B x j hW hJ hWidth hWord
  obtain ⟨bs,E,hb,hE,hEB,hEV,hEF⟩ := const_address_replay v s.state s.stateZero s.stateDim inp head D hFit
  obtain ⟨cs,V,hc,hV,hVB,hVI,hVJ,hVF⟩ := both_moves_replay s.heads di dw inp head i j E
    (by rwa [hEF _ s.stateInput,hDF _ s.hInput])
    (by rwa [hEF _ s.stateWork,hDF _ s.hWork])
    (by rwa [hEF _ s.stateInputLim,hDF _ s.hInLimit])
    (by rwa [hEF _ s.stateWorkLim,hDF _ s.hWorkLimit])
  let Ecmd := constAddressCommand v s.state
  let Vcmd := bothMoves s.heads di dw
  let nextE : Fin (constantAddressSize v) → Fin bothMovesSize := fun _ => Vcmd.initial
  have he : resumeConfig nextE (constAddressForm v s.state ⟨v+1,by omega⟩ head base E.tape)
      =bothMovesStart s.heads di head base E.tape := rfl
  have hMid := hE.chain_first Ecmd Vcmd (constAddressStop v) nextE bothMovesExit
    inp 0 (he.symm ▸ hV)
  obtain ⟨hMidB,_⟩ := hE.chain_bounded Ecmd Vcmd (constAddressStop v) nextE inp 0 hEB (he.symm ▸ hVB)
  let Dcmd := stablePatchCommand s.tape s.stable b
  let MD := liveUpdateTail s v di dw
  let nextD : Fin stablePatchSize → Fin (liveTailSize v) := fun _ => MD.initial
  have hd : resumeConfig nextD (stablePatchDone s.tape b head base D.tape)=
      mapConfig leftPC (constAddressForm v s.state (constAddress v s.state).entry head base D.tape) := by
    obtain ⟨pc,hpc⟩ := driveStart_live (addressedPatchDriver s.tape b) 12 head (2*(base+1)) D.tape
    simp only [stablePatchDone,addressedPatchDone,hpc,mapConfig,resumeConfig,constAddressForm,
      driveStart_at_entry,nextD,MD,liveUpdateTail,link,constAddressCommand,singleChoice]
  let tailStop := rightExit (q:=constantAddressSize v) bothMovesExit
  let tailDone := mapConfig (rightPC (q:=constantAddressSize v))
    (bothMovesDone s.heads dw (move di i).isSome (move dw j).isSome head base V.tape)
  have hTail : FirstExit MD inp tailStop
      (resumeConfig nextD (stablePatchDone s.tape b head base D.tape)) (bs++0::cs) tailDone := by
    rw [hd]
    exact hMid
  have hTailB : BoundedTrace MD inp (2*(base+1+C*W))
      (resumeConfig nextD (stablePatchDone s.tape b head base D.tape)) (bs++0::cs) := by
    rw [hd]
    exact hMidB
  have hFinal := FirstExit.chain_first Dcmd MD stablePatchExit nextD tailStop inp 0 hD hTail
  obtain ⟨hFinalB,_⟩ := FirstExit.chain_bounded Dcmd MD stablePatchExit nextD inp 0 hD hDB hTailB
  have hf (p : Fin slots) (pS : p≠s.state) (pI : p≠s.heads.inputIndex)
      (pJ : p≠s.heads.workIndex) (pP : ∀ d, p≠s.tape.patch.col d) :
      column p V.rows=column p B.rows :=
    ((hVF p pI pJ).trans (hEF p pS)).trans (hDF p pP)
  refine ⟨as++0::(bs++0::cs),V,?_,hFinal,hFinalB,?_,?_,hVI,hVJ,hf⟩
  · simp only [List.length_append,List.length_cons,Nat.add_mul] at ha hb hc ⊢
    omega
  · rwa [hVF _ s.stateInput.symm s.stateWork.symm]
  · rwa [hVF _ (s.hInput _).symm (s.hWork _).symm, hEF _ s.stateTape]

theorem live_update_choice_blind (s : LiveUpdateLayout) (v : ℕ) (b : Bool)
    (di dw : Direction) : ∀ p x y a e,
    (liveUpdate s v b di dw).action p x y a=(liveUpdate s v b di dw).action p x y e := by
  unfold liveUpdate
  apply link_action_blind
  · unfold stablePatchCommand
    exact link_action_blind _ _ _ _ (by intros; rfl) (by intros; rfl)
  · unfold liveUpdateTail
    apply link_action_blind
    · intros; rfl
    · unfold bothMoves
      exact link_action_blind _ _ _ _ (by intros; rfl) (by intros; rfl)

set_option maxRecDepth 4096 in
theorem live_instruction_first_return {n k N base W : ℕ} (s : LiveUpdateLayout)
    (v : ℕ) (b : Bool) (di dw : Direction) (inp : Fin n → Bool)
    (head i : Fin (n+2)) (j : Fin k) (x : Fin (2^k)) (B : Bank N base W)
    (hFit : v<2^W) (hW : k≤W)
    (hWidth : value (column s.tape.width B.rows)=W-1)
    (hWord : value (column s.tape.patch.target B.rows)=x.val)
    (hI : value (column s.heads.inputIndex B.rows)=i.val)
    (hJ : value (column s.heads.workIndex B.rows)=j.val)
    (hIL : value (column s.heads.inputLimit B.rows)=n+1)
    (hJL : value (column s.heads.workLimit B.rows)=k-1)
    {w : List (Fin 2)} {p : Config (liveUpdateSize v) n}
    (h : FirstExit (liveUpdate s v b di dw) inp (liveUpdateExit (v:=v))
      (liveUpdateStart (v:=v) s head base B.tape) w p) :
    ∃ V : Bank N base W,
      p=liveUpdateDone (v:=v) s dw (move di i).isSome (move dw j).isSome head base V.tape ∧
      value (column s.state V.rows)=v ∧
      value (column s.tape.patch.target V.rows)=(packedWrite x j b).val ∧
      value (column s.heads.inputIndex V.rows)=((move di i).map Fin.val).getD i.val ∧
      value (column s.heads.workIndex V.rows)=((move dw j).map Fin.val).getD j.val ∧
      ∀ p, p≠s.state → p≠s.heads.inputIndex → p≠s.heads.workIndex →
        (∀ d, p≠s.tape.patch.col d) → column p V.rows=column p B.rows := by
  obtain ⟨_,V,_,he,_,hs,ht,hi,hj,hF⟩ :=
    live_instruction_replay s v b di dw inp head i j x B hFit hW hWidth hWord hI hJ hIL hJL
  exact ⟨V,h.same_result (step_blind_of_action _ inp (live_update_choice_blind s v b di dw)) he,
    hs,ht,hi,hj,hF⟩

/-- Readback specification for the field-update interface. The two
physical flags are tested before using any field as a successor. -/
def liveReadback {q n k : ℕ} (s : LiveUpdateLayout) (fi fj : Bool)
    (ys : List (Wide.Row slots)) : Option (Packed q n k) :=
  if fi && fj then
    let a := value (column s.state ys)
    let i := value (column s.heads.inputIndex ys)
    let j := value (column s.heads.workIndex ys)
    let x := value (column s.tape.patch.target ys)
    if ha : a<q then
      if hi : i<n+2 then
        if hj : j<k+1 then
          if hx : x<2^(k+1) then some (some (some (⟨a,ha⟩,⟨i,hi⟩,⟨j,hj⟩,⟨x,hx⟩)))
          else none
        else none
      else none
    else none
  else some (some none)

theorem live_readback_step {q c n k : ℕ} (s : LiveUpdateLayout) (M : Program q c)
    (inp : Fin n → Bool) (sourceState nextState : Fin q) (a : Fin c) (b : Bool) (di dw : Direction)
    (i : Fin (n+2)) (j : Fin (k+1)) (x : Fin (2^(k+1))) (ys : List (Wide.Row slots))
    (hOp : M.action sourceState (readInput inp i) (x.val.testBit j.val) a=
      .next nextState b di dw)
    (hS : value (column s.state ys)=nextState.val)
    (hT : value (column s.tape.patch.target ys)=(packedWrite x j b).val)
    (hI : value (column s.heads.inputIndex ys)=((move di i).map Fin.val).getD i.val)
    (hJ : value (column s.heads.workIndex ys)=((move dw j).map Fin.val).getD j.val) :
    liveReadback s (move di i).isSome (move dw j).isSome ys=
      some (packedStep M inp (some (some (sourceState,i,j,x))) a) := by
  cases hi : move di i <;> cases hj : move dw j
  · simp [liveReadback, packedStep,hOp,hi,hj]
  · simp [liveReadback, packedStep,hOp,hi,hj]
  · simp [liveReadback, packedStep,hOp,hi,hj]
  · rename_i i' j'
    simp [liveReadback,packedStep,hOp,hi,hj,hS,hT,hI,hJ,nextState.isLt,
      i'.isLt,j'.isLt,(packedWrite x j b).isLt]

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
