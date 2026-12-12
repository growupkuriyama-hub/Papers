import P11.TwoTrackComputedQuery

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def edge (i j : Fin 3) : Bool := (i.val==0 && j.val==2) || (i.val==2 && j.val==1)

private def tape (row col p : ℕ) : Symbol :=
  if p=2 ∨ p=27 then Counter.marker
  else if 2<p ∧ p<27 then
    let r := (p-3)/6
    let c := (p-3)%6
    let v := if c=0 then 0 else if c=1 then row else if c=2 then 3
             else if c=3 then col+1 else if c=4 then 11 else 9
    Counter.payload (v.testBit r)
  else blank

private def composed (row col : Fin 3) (i : Fin 11) : Bool :=
  let m := compile (Wide.computedQuery (0 : Fin 6) 1 2 3 4)
  let D := Wide.multiplyAdd (0 : Fin 6) 1 2 3
  let ptr := 1+3*row.val+col.val
  let fuel := 4*((2*row.val+1)*(4*24+3)+1+4*24+i.val+7+(ptr+1)*(4*24+3))
  let p₀ := encode (mapConfig leftPC (Wide.driveStart D 0 i 3 (tape row.val col.val)))
  let compact := fun (p : UnboundedState _ 9) =>
    match p with
    | some (some (s,i,j,t)) =>
      let a := (List.range 58).toArray.map t
      some (some (s,i,j,fun k => a[k]?.getD false))
    | p => p
  let step := unboundedStep m (Wide.flatMatrix edge)
  let (p,ok) := (List.range fuel).foldl (fun (p,ok) k =>
    let p' := step p 0
    (if k%64=0 then compact p' else p',ok && decide (workHead p'≤55))) (p₀,true)
  match p with
  | some (some (s,i,j,t)) =>
    let q : Fin (3*Wide.size 6+(Wide.size 6+(2+(2+(Wide.size 6+4))))) :=
      rightPC (rightPC (rightPC (rightPC (rightPC (Counter.symbolPC (.bit (edge row col)))))))
    ok && (s==(phaseCodec _).symm (aligned q)) && (i.val==ptr) && (j==4) &&
      (List.range 58).all (fun p =>
        let c := (p/2-3)%6
        if 2<p/2 ∧ p/2<27 then
          if c=1 ∨ c=4 then true
          else if c=3 then t p==pack (fun j => Counter.payload (ptr.testBit ((j-3)/6))) p
          else t p==pack (tape row.val col.val) p
        else t p==pack (tape row.val col.val) p)
  | _ => false

example : composed 0 2 10 = true := by native_decide
example : composed 2 0 9 = true := by native_decide
example : composed 2 1 1 = true := by native_decide
example : composed 2 2 10 = true := by native_decide
