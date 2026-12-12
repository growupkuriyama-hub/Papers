import P11.TwoTrackUnaryParameter

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def bank (width initial p : ℕ) : Symbol :=
  if p=2 ∨ p=3+4*width then Counter.marker
  else if 2<p ∧ p<3+4*width then
    let j := (p-3)%4
    let r := (p-3)/4
    Counter.payload ((if j=0 then 0 else if j=2 then initial else 3).testBit r)
  else if p=1 then Counter.payload true else blank

private def check {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (width initial count : ℕ) (stop : Option ℕ) : Bool :=
  let D := Wide.unaryParameter (0 : Fin 4) 2
  let m := compile (Wide.drive D)
  let target := (phaseCodec _).symm
    (aligned (Wide.drivePC (2 : Fin 3) ((D.cmd 2).macro (c:=1)).initial))
  let p₀ := encode (Wide.driveStart D 0 i 3 (bank width initial))
  let finished := fun p : UnboundedState _ n =>
    match p with
    | some (some (s,_,_,_)) => s==target
    | _ => false
  let fuel := 4*((2*count+1)*(4*(4*width)+3))
  let bound := 2*(3+4*width)+1
  let (p,ok) := (List.range fuel).foldl (fun (p,ok) _ =>
    let p' := if finished p then p else unboundedStep m input p 0
    (p',ok && decide (workHead p'≤bound))) (p₀,true)
  ok && match p,stop with
  | some none,none => true
  | some (some (_,i,p',u)),some j =>
    finished p && (i.val==j) && (p'==6) &&
    (List.range (bound+3)).all (fun x => u x==pack (bank width (initial+count)) x)
  | _,_ => false

-- Skip the leading false bit. Three ones are loaded into one column.
example : check (fun j : Fin 6 => 0<j.val && j.val<4) 2 3 1 3 (some 6) = true := by native_decide
example : check (fun _ : Fin 1 => false) 1 3 2 0 (some 2) = true := by native_decide
example : check (fun _ : Fin 1 => false) 1 0 0 0 (some 2) = true := by native_decide
-- Truncated unary input and overflow must not become a valid field.
example : check (fun _ : Fin 2 => true) 1 3 0 2 none = true := by native_decide
example : check (fun j : Fin 2 => j.val=0) 1 1 1 1 none = true := by native_decide
