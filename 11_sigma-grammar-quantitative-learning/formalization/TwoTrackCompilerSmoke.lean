import P11.TwoTrackSpace

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph

private def machine : TwoTrack.Source 3 2 where
  initial := 0
  action p x b a :=
    if p=0 then
      if a=1 then .next 1 (true,true) .right .right else .reject
    else if p=1 then .next 2 b .stay .left
    else if b=(true,true) then
      match x with
      | .bit true => .accept
      | _ => .reject
    else .reject

-- Only the second choice of each four-step packet reaches the source.
private def trace : List (Fin 2) := [0,1,0,0,1,0,1,1,0,0,0,0]
private def run (k : ℕ) (b : Bool) :=
  read (step (k:=k) (TwoTrack.compile machine) (fun _ : Fin 1 => b))
    (start (TwoTrack.compile machine)) trace

example : (run 3 true).isNone=true := by native_decide
-- Two virtual cells need four bits, not three.
example : (run 2 true).isNone=false := by native_decide
example : (run 3 false).isNone=false := by native_decide

private def badLeft : TwoTrack.Source 1 1 where
  initial := 0
  action _ _ x _ := .next 0 x .stay .left

example : (read (unboundedStep (TwoTrack.compile badLeft) (fun i : Fin 0 => i.elim0))
    (unboundedStart (TwoTrack.compile badLeft)) [0,0,0,0]).isSome=true := by native_decide
example : (read (unboundedStep (TwoTrack.compile badLeft) (fun i : Fin 0 => i.elim0))
    (unboundedStart (TwoTrack.compile badLeft)) [0,0,0,0]).join.isNone=true := by native_decide
