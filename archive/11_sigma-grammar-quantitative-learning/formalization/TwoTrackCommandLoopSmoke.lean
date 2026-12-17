import P11.TwoTrackCommandPad

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open CommandLoop

private def tiny : Source 2 2 where
  initial := 0
  action p _ x _ := if p=0 then .next 1 x .stay .stay else .reject

private def wide : Source 3 2 where
  initial := 0
  action p _ x _ := if p=0 then .next 1 x .stay .stay
    else if p=1 then .next 2 x .stay .stay else .reject

private def D (stopAt : Fin 2) : Driver 2 3 1 2 where
  cmd p := if p=0 then pad (by decide : 2≤3) tiny else wide
  entry := 0
  returned p s := if (if p=0 then padExit (fun x : Fin 2 => x.val==1) s else s.val==2)
    then some 0 else none
  branch p _ x _ a :=
    match x with
    | .rightEnd => if p=stopAt ∧ a=1 then .accept else .reject
    | .bit false => .reject
    | _ => .next (if p=0 then 1 else 0) .right .stay

private def check (stopAt : Fin 2) (xs : List Bool) (a : Fin 2) : Bool :=
  let M := compile (program (D stopAt))
  let input : Fin xs.length → Bool := fun i => xs[i]
  let s := encode (mapConfig (pc (0 : Fin 2)) (initial tiny |> mapConfig (Fin.castLE (by decide : 2≤3))))
  let step := unboundedStep M input
  let (p,ok) := List.foldl (fun (p,ok) a =>
    let r := step p a
    (r,ok && decide (workHead r≤1))) (s,true) (List.replicate 160 a)
  p.isNone && ok

example : check 1 [true,true] 1=true := by native_decide
example : check 0 [true,true,true] 1=true := by native_decide
example : check 0 [true,true] 1=false := by native_decide
example : check 0 [true,false,true] 1=false := by native_decide
example : check 1 [true,true] 0=false := by native_decide
