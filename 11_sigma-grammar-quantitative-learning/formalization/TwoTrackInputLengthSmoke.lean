import P11.TwoTrackInputLength

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.Complexity.WorkTape.TwoTrack.Length
open P11.FixedTyping.LabelledGraph

private def check {n : ℕ} (input : Fin n → Bool) (w : ℕ) : Bool :=
  let m := compile program
  let step := unboundedStep m input
  let fuel := 4*(n*(2*w+4)+3)
  let bound := 2*w+3
  let init := unboundedStart m (n:=n)
  let result := (List.replicate fuel (0 : Fin 1)).foldl
    (fun (p,ok) a => (step p a, ok && decide (workHead (step p a)≤bound)))
    (init,decide (workHead init≤bound))
  let expected : ℕ → Symbol := fun j =>
    if j=0 ∨ j=w+1 then Counter.marker
    else if 0<j ∧ j≤w then Counter.payload (n.testBit (j-1)) else blank
  match result.1 with
  | some (some (s,i,p,t)) =>
    result.2 && (s == (phaseCodec 7).symm (aligned 6)) && (i.val==n+1) && (p==0) &&
    (List.range (2*(w+4))).all (fun k => t k==pack expected k)
  | _ => false

example : check (fun _ : Fin 0 => false) 0 = true := by native_decide
example : check (fun _ : Fin 1 => false) 1 = true := by native_decide
example : check (fun _ : Fin 3 => false) 2 = true := by native_decide
example : check (fun _ : Fin 4 => true) 3 = true := by native_decide
example : check (fun j : Fin 7 => j.val%2=0) 3 = true := by native_decide
example : check (fun j : Fin 8 => j.val%2=0) 4 = true := by native_decide
example : check (fun _ : Fin 17 => true) 5 = true := by native_decide
example : check (fun _ : Fin 17 => false) 5 = true := by native_decide
-- A bound too small at the 7-to-8 growth boundary must fail the check.
example : check (fun _ : Fin 8 => true) 3 = false := by native_decide
