import P11.TwoTrackWalkControls

open P11.Complexity.WorkTape.TwoTrack
open Outgoing

private def rows (w cur goal : ℕ) : List (Wide.Row C) :=
  (List.range 3).map fun i p =>
    (if p=fuel then w else if p=rowSlot then cur else if p=target then goal else 0).testBit i

example : (decrement.effect (rows 0 0 0)).1=true := by decide
example : (decrement.effect (rows 1 2 3)).1=false := by decide
example : Counter.value (Wide.column fuel (decrement.effect (rows 1 2 3)).2)=0 := by decide
example : Counter.value (Wide.column rowSlot (decrement.effect (rows 1 2 3)).2)=2 := by decide
example : (compareTarget.effect (rows 5 4 4)).1=false := by decide
example : (compareTarget.effect (rows 5 4 5)).1=true := by decide
example : ExactWalk (fun _ _ => false) (0 : Fin 1) 3 0 :=
  exact_stays (fun _ _ => false) 0 3

open P11.Complexity.WorkTape

private def arc (existsEdge : Bool) (x y : Fin 2) : Bool :=
  existsEdge && x.val==1 && y.val==0

private def tape (remaining goal p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let c := (p-2)%8
    let v := if c=0 then goal else if c=1 then 0 else if c=2 then 2 else if c=3 then 1
      else if c=7 then remaining else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def check (remaining goal : ℕ) (existsEdge : Bool) : Bool :=
  let M := compile (CommandLoop.program walkDriver)
  let inp := Wide.graphInput (Wide.graphArc (arc existsEdge)) (1 : Fin 2) 0
  let s := encode (mapConfig (CommandLoop.pc (0 : Fin 3))
    (walkStart (8 : Fin (Wide.graphSize (1 : Fin 2) 0+2)) 1 (tape remaining goal)))
  let step := unboundedStep M inp
  let (p,ok) := (List.range 32000).foldl (fun (p,ok) tick =>
    let u := step p 0
    let v := match u with
      | some (some (s,i,j,t)) =>
        if tick%64=0 then
          let buf := (List.range 70).toArray.map t
          some (some (s,i,j,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,ok && decide (workHead u≤69))) (s,true)
  p.isNone && ok

example : check 0 1 false=true := by native_decide
example : check 0 0 true=false := by native_decide
example : check 1 0 true=true := by native_decide
example : check 3 0 true=true := by native_decide
example : check 3 0 false=false := by native_decide
