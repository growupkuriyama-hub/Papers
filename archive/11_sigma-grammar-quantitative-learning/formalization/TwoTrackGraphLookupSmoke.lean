import P11.TwoTrackGraphLookup

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def edge (i j : Fin 2) : Bool := (i.val==1 && j.val==0)

private def layout (row col p : ℕ) : Symbol :=
  if p=2 ∨ p=27 then Counter.marker
  else if 2<p ∧ p<27 then
    let r := (p-3)/6
    let c := (p-3)%6
    let x := if c=1 then row else if c=2 then 2 else if c=3 then col else if c=5 then 9 else 0
    Counter.payload (x.testBit r)
  else if p=1 then Counter.payload true else blank

private def check (row col : Fin 2) (start : Fin (Wide.graphSize (1 : Fin 2) 0+2)) : Bool :=
  let input := Wide.graphInput edge 1 0
  let M := compile (Wide.graphLookup (0 : Fin 6) 1 2 3)
  let p₀ := encode (mapConfig leftPC (Wide.originStart (F:=3) start 3 (layout row.val col.val)))
  let q : Fin (7+(3*Wide.size 6+(Wide.size 6+4))) :=
    rightPC (rightPC (rightPC (Counter.symbolPC (.bit (edge row col)))))
  let final := (phaseCodec _).symm (aligned q)
  let fuel := 4*(start.val+Wide.graphPrefix (1 : Fin 2) 0+3+1+(2*row.val+1)*(4*24+3)+1+
    (Wide.graphOffset row col+1)*(4*24+3))
  let step := unboundedStep M input
  let (p,ok) := (List.range fuel).foldl (fun (p,ok) k =>
    let u := step p 0
    let v := match u with
    | some (some (s,i,j,t)) =>
      if k%64=0 then
        let a := (List.range 58).toArray.map t
        some (some (s,i,j,fun k => a[k]?.getD false))
      else u
    | _ => u
    (v,ok && decide (workHead u≤55))) (p₀,true)
  match p with
  | some (some (s,i,j,u)) =>
    ok && (s==final) && (i.val==(Wide.graphDataAt (1 : Fin 2) 0 row col).val) && (j==4) &&
      (List.range 58).all (fun p =>
        let k := p/2
        if 2<k ∧ k<27 ∧ ((k-3)%6=1 ∨ (k-3)%6=3) then true
        else u p==pack (layout row.val col.val) p)
  | _ => false

-- Encoded vertices stay fixed. Lookup parameters instead vary with
-- a hypothetical counting phase, and the input head can be anywhere.
example : check 1 0 0 = true := by native_decide
example : check 0 1 9 = true := by native_decide
example : check 1 1 11 = true := by native_decide
