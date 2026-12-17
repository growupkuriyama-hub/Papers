import P11.TwoTrackBankInit

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.FixedTyping.LabelledGraph

private def check (n : ℕ) (w : ℕ) : Bool :=
  let m := compile (RowStride.widen Length.program)
  let step := unboundedStep m (fun i : Fin n => i.val%2=0)
  let fuel := 16*(n*(2*w+4)+3)
  let bound := 4*w+7
  let p₀ := unboundedStart m (n:=n)
  let result := (List.replicate fuel (0 : Fin 1)).foldl
    (fun (p,ok) a => (step p a,ok && decide (workHead (step p a)≤bound))) (p₀,true)
  let t : ℕ → Symbol := fun p =>
    if p=0 ∨ p=w+1 then Counter.marker
    else if 0<p ∧ p≤w then Counter.payload (n.testBit (p-1)) else blank
  match result.1 with
  | some (some (s,i,p,u)) =>
    (s == (phaseCodec (RowStride.size 7)).symm
        (aligned ((RowStride.codec 7).symm (RowStride.entry 6)))) &&
    result.2 && (i.val==n+1) && (p==0) &&
    (List.range (4*(w+3))).all (fun p => u p==pack (RowStride.spread t) p)
  | _ => false

example : check 0 0 = true := by native_decide
example : check 1 1 = true := by native_decide
example : check 3 2 = true := by native_decide
example : check 4 3 = true := by native_decide
example : check 8 4 = true := by native_decide
example : check 17 5 = true := by native_decide
example : check 8 3 = false := by native_decide
