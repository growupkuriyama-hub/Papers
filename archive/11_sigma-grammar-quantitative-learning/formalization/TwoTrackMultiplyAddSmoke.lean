import P11.TwoTrackMultiplyAdd

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def tape (w v k a p : ℕ) : Symbol :=
  if p=2 ∨ p=3+5*w then Counter.marker
  else if 2<p ∧ p<3+5*w then
    let j := (p-3)%5
    let b := if j=1 then v else if j=2 then k else if j=3 then a else if j=4 then 13 else 0
    Counter.payload (b.testBit ((p-3)/5))
  else if p=1 then Counter.payload true else blank

private def check (w v k a expected : ℕ) : Bool :=
  let D := Wide.multiplyAdd (0 : Fin 5) 1 2 3
  let m := compile (Wide.drive D)
  let exit : Fin _ := (phaseCodec _).symm
    (aligned (Wide.drivePC (2 : Fin 3) ((D.cmd 2).macro (c:=1)).initial))
  let p₀ := encode (Wide.driveStart D 0 (2 : Fin 4) 3 (tape w v k a))
  let finished := fun p : UnboundedState _ 2 =>
    match p with
    | some (some (s,_,_,_)) => s==exit
    | _ => false
  let fuel := 4*((2*v+1)*(4*(5*w)+3))
  let bound := 2*(3+5*w)+1
  let (p,ok) := (List.range fuel).foldl (fun (p,ok) _ =>
    let p' := if finished p then p else unboundedStep m (fun i : Fin 2 => i.val=1) p 0
    (p',ok && decide (workHead p'≤bound))) (p₀,true)
  match p with
  | some (some (_,i,j,t)) =>
    ok && finished p && (i.val==2) && (j==6) &&
    (List.range (bound+3)).all (fun p => t p==pack (tape w (2^w-1) k expected) p)
  | _ => false

example : check 4 0 3 4 4 = true := by native_decide
example : check 4 2 3 4 10 = true := by native_decide
example : check 4 3 4 3 15 = true := by native_decide
example : check 0 0 0 0 0 = true := by native_decide
-- The physical operation is modular on overflow; the ordinary
-- arithmetic theorem is deliberately restricted to non-wrap inputs.
example : check 4 2 3 13 3 = true := by native_decide
