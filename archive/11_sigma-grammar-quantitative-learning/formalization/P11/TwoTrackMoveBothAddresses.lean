import P11.TwoTrackRegisterMove
import P11.TwoTrackTaggedControl

/-! Two source heads represented in separate work-bank columns.
Both flags are retained, so crossing either endpoint is detected
without using the physical caller's input head as scratch. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open Counter (value)
open Wide (column)

structure TwoHeadSlots where
  inputIndex : Fin slots
  workIndex : Fin slots
  inputLimit : Fin slots
  workLimit : Fin slots
  distinct : inputIndex≠workIndex
  inputBelow : inputIndex≠workLimit
  inputZero : ev zero≠inputIndex
  inputDim : ev dim≠inputIndex
  workZero : ev zero≠workIndex
  workDim : ev dim≠workIndex

def moveFlag (p : Fin addressMoveSize) : Fin 2 :=
  finTwoEquiv.symm (((finProdFinEquiv (m:=4) (n:=Wide.size slots)).symm p).1==2)

@[simp] theorem move_flag_label (v : Bool) (p : Fin (Wide.size slots)) :
    moveFlag (Wide.drivePC (if v then 2 else 3) p)=finTwoEquiv.symm v := by
  simp only [moveFlag,Wide.drivePC,Equiv.symm_apply_apply]
  cases v <;> rfl

abbrev bothMovesSize := addressMoveSize+2*addressMoveSize

def bothMovesResume (s : TwoHeadSlots) (dw : Direction) (p : Fin addressMoveSize) :
    Fin (2*addressMoveSize) :=
  tagPC (moveFlag p) (addressMoveCommand dw s.workLimit s.workIndex).initial

def bothMoves (s : TwoHeadSlots) (di dw : Direction) : Source bothMovesSize 2 :=
  link (addressMoveCommand di s.inputLimit s.inputIndex)
    (tagged 0 (addressMoveCommand dw s.workLimit s.workIndex))
    addressMoveStop (bothMovesResume s dw)

def bothMovesExit : Fin bothMovesSize → Bool := rightExit (tagExit addressMoveStop)

def bothMovesStart {n : ℕ} (s : TwoHeadSlots) (di : Direction) (i : Fin (n+2))
    (base : ℕ) (t : ℕ → Symbol) : Config bothMovesSize n :=
  mapConfig leftPC (addressMoveForm di s.inputLimit s.inputIndex 0 i base t)

def bothMovesDone {n : ℕ} (s : TwoHeadSlots) (dw : Direction) (ui uw : Bool) (i : Fin (n+2))
    (base : ℕ) (t : ℕ → Symbol) : Config bothMovesSize n :=
  mapConfig rightPC (mapConfig (tagPC (finTwoEquiv.symm ui))
    (addressMoveForm dw s.workLimit s.workIndex (if uw then 2 else 3) i base t))

private theorem both_moves_entry {n : ℕ} (s : TwoHeadSlots) (di dw : Direction)
    (v : Bool) (i : Fin (n+2)) (base : ℕ) (t : ℕ → Symbol) :
    resumeConfig (bothMovesResume s dw)
      (addressMoveForm di s.inputLimit s.inputIndex (if v then 2 else 3) i base t)=
    mapConfig (tagPC (finTwoEquiv.symm v))
      (addressMoveForm dw s.workLimit s.workIndex 0 i base t) := by
  change some (some (tagPC (moveFlag (Wide.drivePC (if v then 2 else 3) _)) _,i,2*(base+1),t))=_
  rw [move_flag_label]
  rfl

theorem both_moves_replay {n k N base W : ℕ} (s : TwoHeadSlots) (di dw : Direction)
    (inp : Fin n → Bool) (head i : Fin (n+2)) (j : Fin k) (B : Bank N base W)
    (hI : value (column s.inputIndex B.rows)=i.val)
    (hJ : value (column s.workIndex B.rows)=j.val)
    (hIL : value (column s.inputLimit B.rows)=n+1)
    (hJL : value (column s.workLimit B.rows)=k-1) :
    ∃ (w : List (Fin 2)) (V : Bank N base W),
      w.length≤4*(4*(slots*W)+3)+1 ∧
      FirstExit (bothMoves s di dw) inp bothMovesExit (bothMovesStart s di head base B.tape) w
        (bothMovesDone s dw (move di i).isSome (move dw j).isSome head base V.tape) ∧
      BoundedTrace (bothMoves s di dw) inp (2*(base+1+C*W)) (bothMovesStart s di head base B.tape) w ∧
      value (column s.inputIndex V.rows)=((move di i).map Fin.val).getD i.val ∧
      value (column s.workIndex V.rows)=((move dw j).map Fin.val).getD j.val ∧
      ∀ p, p≠s.inputIndex → p≠s.workIndex → column p V.rows=column p B.rows := by
  obtain ⟨us,U,hl,hU,hUB,hUI,hUF⟩ := address_move_replay di s.inputLimit s.inputIndex
    s.inputZero s.inputDim inp head B i hI (by simpa using hIL)
  obtain ⟨vs,V,hm,hV,hVB,hVJ,hVF⟩ := address_move_replay dw s.workLimit s.workIndex
    s.workZero s.workDim inp head U j (by rwa [hUF _ s.distinct.symm])
    (by rwa [hUF _ s.inputBelow.symm])
  let f := finTwoEquiv.symm (move di i).isSome
  obtain ⟨hv,hvb⟩ := hV.tag f (0 : Fin 2) hVB
  have he := both_moves_entry s di dw (move di i).isSome head base U.tape
  let M := addressMoveCommand di s.inputLimit s.inputIndex
  let N := tagged (0 : Fin 2) (addressMoveCommand dw s.workLimit s.workIndex)
  have hx := hU.chain_first M N addressMoveStop (bothMovesResume s dw) (tagExit addressMoveStop)
    inp 0 (he.symm ▸ hv)
  obtain ⟨hb,_⟩ := hU.chain_bounded M N addressMoveStop (bothMovesResume s dw) inp 0
    hUB (he.symm ▸ hvb)
  refine ⟨us++0::vs,V,?_,hx,hb,by rwa [hVF _ s.distinct],hVJ,?_⟩
  · simp only [List.length_append,List.length_cons,Nat.mul_add] at hl hm ⊢
    omega
  · intro p pI pJ
    exact (hVF p pJ).trans (hUF p pI)

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
