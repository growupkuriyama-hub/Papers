import P11.TwoTrackCounterLink

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.Complexity.WorkTape.TwoTrack.Counter
open P11.FixedTyping.LabelledGraph

private def caller : Source 3 1 where
  initial := 0
  action p _ x _ :=
    if p=0 then
      if x=marker then .next 1 x .stay .right else .reject
    else if p=1 then
      if x=payload true then .accept else .reject
    else .reject

private def resume (p : Fin 5) : Fin 3 := if p=donePC true then 2 else 0
private def pair : Source (5+3) 1 := link (program true) caller exit resume

private def tape (b : Bool) (j : ℕ) : Symbol :=
  if j=0 ∨ j=2 then marker else if j=1 then payload b else blank

private def check (b : Bool) :
    UnboundedState (controlSize (5+3)) 0 :=
  read (unboundedStep (compile pair) (fun i : Fin 0 => i.elim0))
    (encode (mapConfig leftPC (live scanPC 0 1 (tape b)))) (List.replicate 48 0)

-- The caller sees the left delimiter, then reads the updated payload.
example : (check false).isNone=true := by native_decide
-- The overflow flag dispatches to a different, rejecting entry point.
example : (check true).join.isNone=true ∧ (check true).isSome=true := by native_decide
