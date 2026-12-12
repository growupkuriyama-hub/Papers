import P11.TwoTrackQueryReturn

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def edge (i j : Fin 2) : Bool := (i.val==1 && j.val==0)

private def tape (row col p : ℕ) : Symbol :=
  if p=2 ∨ p=21 then Counter.marker
  else if 2<p ∧ p<21 then
    let r := (p-3)/6
    let c := (p-3)%6
    let v := if c=1 then row else if c=2 then 2 else if c=3 then col+1 else if c=5 then 5 else 0
    Counter.payload (v.testBit r)
  else blank

private def caller (target : Bool) : Source 2 2 where
  initial := 0
  action p x t a :=
    let b := p.val==1
    if b=target ∧ x=.bit b ∧ t=Counter.marker ∧ a=1 then .accept else .reject

private def check (row col : Fin 2) (i : Fin 6) (target : Bool) (a : Fin 2) : Bool :=
  let M := compile (Wide.queryCall (0 : Fin 6) 1 2 3 4 (caller target) (fun x => if x then 1 else 0))
  let ptr := 1+2*row.val+col.val
  let fuel := 4*((2*row.val+1)*(4*18+3)+1+4*18+i.val+7+(ptr+1)*(4*18+3)+2)
  let p₀ := encode (mapConfig leftPC (Wide.queryStart (0 : Fin 6) 1 2 3 i 3 (tape row.val col.val)))
  let compact := fun (p : UnboundedState _ 4) =>
    match p with
    | some (some (s,i,j,t)) =>
      let bank := (List.range 44).toArray.map t
      some (some (s,i,j,fun k => bank[k]?.getD false))
    | p => p
  let step := unboundedStep M (Wide.flatMatrix edge)
  let (p,ok) := (List.range fuel).foldl (fun (p,ok) k =>
    let p' := step p a
    (if k%64=0 then compact p' else p',ok && decide (workHead p'≤43))) (p₀,true)
  p.isNone && ok

example : check 1 0 5 true 1 = true := by native_decide
example : check 1 0 5 false 1 = false := by native_decide
example : check 1 0 5 true 0 = false := by native_decide
example : check 0 1 3 false 1 = true := by native_decide
example : check 0 1 3 true 1 = false := by native_decide
