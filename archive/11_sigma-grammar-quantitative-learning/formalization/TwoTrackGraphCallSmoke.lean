import P11.TwoTrackGraphCall

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def edge (i j : Fin 2) : Bool := i.val==1 && j.val==0

private def tape (row col p : ℕ) : Symbol :=
  if p=2 ∨ p=23 then Counter.marker
  else if 2<p ∧ p<23 then
    let k := (p-3)%5
    let r := (p-3)/5
    let v := if k=1 then row else if k=2 then 2 else if k=3 then col else if k=4 then 11 else 0
    Counter.payload (v.testBit r)
  else blank

private def caller (wanted : Bool) : Source 2 2 where
  initial := 0
  action p x u a :=
    let bit := p.val==1
    if bit=wanted ∧ x=.bit bit ∧ u=Counter.marker ∧ a=1 then .accept else .reject

private def check (row col : Fin 2) (wanted : Bool) (a : Fin 2) : Bool :=
  let M := compile (Wide.graphEdgeCall (0 : Fin 5) 1 2 3 (caller wanted) (fun x => if x then 1 else 0))
  let p₀ := encode (mapConfig leftPC (mapConfig leftPC
    (Wide.originStart (F:=3) (11 : Fin (Wide.graphSize (1 : Fin 2) 0+2)) 3 (tape row.val col.val))))
  let step := unboundedStep M (Wide.graphInput edge 1 0)
  let fuel := 4*(11+6+3+1+(2*row.val+1)*(4*20+3)+1+(Wide.graphOffset row col+1)*(4*20+3)+2)
  let (p,ok) := (List.range fuel).foldl (fun (p,ok) tick =>
    let u := step p a
    let v := match u with
    | some (some (s,i,j,t)) =>
      if tick%64=0 then
        let buf := (List.range 50).toArray.map t
        some (some (s,i,j,fun k => buf[k]?.getD false))
      else u
    | _ => u
    (v,ok && decide (workHead u≤47))) (p₀,true)
  p.isNone && ok

example : check 1 0 true 1=true := by native_decide
example : check 1 0 true 0=false := by native_decide
example : check 0 1 false 1=true := by native_decide
example : check 0 1 true 1=false := by native_decide
