import P13.PhysicalInitHandoff

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter

private def check (r n w : ℕ) : Bool :=
  let m := compile (lengthEntryProgram r)
  let step := unboundedStep m (fun i : Fin n => i.val%2=1)
  let size := 2^r
  let fuel := 4*(4^r*(n*(2*w+4)+3)+1+size)
  let bound := 2*(size*(w+2))-1
  let p₀ := unboundedStart m (n:=n)
  let cells := 2*(size*(w+3))
  -- Materialize the checked prefix occasionally so thousands of
  -- single-cell updates do not nest interpreter closures.
  let trim := fun (p : UnboundedState _ n) =>
    match p with
    | some (some (s,i,j,t)) =>
      let data := (List.range cells).toArray.map t
      some (some (s,i,j,fun k => data[k]?.getD false))
    | p => p
  let result := (List.range fuel).foldl
    (fun (p,ok) k =>
      let p' := step p 0
      (if k%64=0 then trim p' else p',ok && decide (workHead p'≤bound))) (p₀,true)
  let frame : ℕ → Symbol := fun p =>
    let row := p/size
    if row=0 ∨ row=w+1 then Counter.marker
    else if row≤w then Counter.payload (p%size=0 ∧ n.testBit (row-1)) else blank
  match result.1 with
  | some (some (_,i,p,u)) =>
    result.2 && (i.val==n+1) && (p==2*size) &&
    (List.range (2*(size*(w+3)))).all (fun p => u p==pack frame p)
  | _ => false

example : check 0 3 2 = true := by native_decide
example : check 1 3 2 = true := by native_decide
example : check 2 0 0 = true := by native_decide
example : check 2 4 3 = true := by native_decide
example : check 2 7 3 = true := by native_decide
example : check 3 4 3 = true := by native_decide
example : check 3 4 2 = false := by native_decide

#check @compiled_blank_length_entry
