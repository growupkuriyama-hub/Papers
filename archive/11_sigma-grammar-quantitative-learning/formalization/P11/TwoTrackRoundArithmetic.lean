import P11.TwoTrackRoundQuery

/-! Arithmetic commands used by the descending outer query scan.
Unlike the inner census count, the round total is live across calls. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open Counter (value)
open Wide (Row column)

def decrementQuery : Wide.Command slots := ⟨.subtract,ev zero,querySlot,true⟩
def incrementRound : Wide.Command slots := ⟨.add,ev zero,roundSlot,true⟩
def incrementDepth : Wide.Command slots := ⟨.add,ev zero,depthSlot,true⟩
def transferRound : Wide.Command slots := ⟨.copy,roundSlot,priorSlot,false⟩
def resetRound : Wide.Command slots := ⟨.copy,ev zero,roundSlot,false⟩
def refillQuery : Wide.Command slots := ⟨.copy,ev dim,querySlot,false⟩

theorem query_zero_iff (ws : List (Row slots)) (hz : value (column (ev zero) ws)=0) :
    (decrementQuery.effect ws).1=true ↔ value (column querySlot ws)=0 :=
  Wide.bank_borrow_iff (ev zero) querySlot ws hz

theorem query_decrement (ws : List (Row slots)) (hz : value (column (ev zero) ws)=0)
    (hf : (decrementQuery.effect ws).1=false) :
    value (column querySlot (decrementQuery.effect ws).2)+1=value (column querySlot ws) := by
  have hh := Wide.subtract_value (ev zero) querySlot true ws
  change (Wide.evaluate .subtract (ev zero) querySlot true ws).1=false at hf
  rw [hz,hf] at hh
  simpa [decrementQuery,Wide.Command.effect,Register.bit] using hh

private theorem increment_value (dst : Fin slots) (ws : List (Row slots))
    (hz : value (column (ev zero) ws)=0) (hfit : value (column dst ws)+1<2^ws.length) :
    (Wide.evaluate .add (ev zero) dst true ws).1=false ∧
      value (column dst (Wide.evaluate .add (ev zero) dst true ws).2)=value (column dst ws)+1 := by
  have hh := Wide.add_value (ev zero) dst true ws
  rw [hz] at hh
  cases hf : (Wide.evaluate .add (ev zero) dst true ws).1 with
  | false =>
    rw [hf] at hh
    exact ⟨rfl,by simpa [Register.bit] using hh⟩
  | true =>
    rw [hf] at hh
    simp [Register.bit] at hh
    omega

theorem round_increment (ws : List (Row slots)) (hz : value (column (ev zero) ws)=0)
    (hfit : value (column roundSlot ws)+1<2^ws.length) :
    (incrementRound.effect ws).1=false ∧
      value (column roundSlot (incrementRound.effect ws).2)=value (column roundSlot ws)+1 :=
  increment_value roundSlot ws hz hfit

theorem depth_increment (ws : List (Row slots)) (hz : value (column (ev zero) ws)=0)
    (hfit : value (column depthSlot ws)+1<2^ws.length) :
    (incrementDepth.effect ws).1=false ∧
      value (column depthSlot (incrementDepth.effect ws).2)=value (column depthSlot ws)+1 :=
  increment_value depthSlot ws hz hfit

theorem transfer_prior (ws : List (Row slots)) :
    column priorSlot (transferRound.effect ws).2=column roundSlot ws :=
  Wide.copy_destination _ _ _ _

theorem clear_round (ws : List (Row slots)) :
    column roundSlot (resetRound.effect ws).2=column (ev zero) ws :=
  Wide.copy_destination _ _ _ _

theorem initial_queries (ws : List (Row slots)) :
    column querySlot (refillQuery.effect ws).2=column (ev dim) ws :=
  Wide.copy_destination _ _ _ _

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
