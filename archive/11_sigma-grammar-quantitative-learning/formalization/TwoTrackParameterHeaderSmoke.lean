import P11.TwoTrackParameterHeader

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def tape (v p : ℕ) : Symbol :=
  if p=2 ∨ p=15 then Counter.marker
  else if 2<p ∧ p<15 then
    let c := (p-3)%4
    let r := (p-3)/4
    Counter.payload ((if c=0 then 0 else if c=2 then v else 2).testBit r)
  else blank

-- Fields 11·0, 0, 1·0, followed by a data bit. The first and third
-- fields target the same register, so the accumulated result is 4.
private def check : Bool :=
    let cols : List (Fin 4) := [2,3,2]
    let M := compile (Wide.headerProgram (0 : Fin 4) cols)
    let input := fun j : Fin 7 => j.val==0 || j.val==1 || j.val==4 || j.val==6
    let q := encode (Wide.headerResult cols (7 : Fin 9) 3 (tape 4))
    let p₀ := encode (Wide.headerStart (0 : Fin 4) cols (1 : Fin 9) 3 (tape 1))
    let (p,ok) := (List.range 2200).foldl (fun (p,ok) tick =>
      let u := unboundedStep M input p 0
      let v := match u with
      | some (some (s,i,p,t)) =>
        if tick%64=0 then
          let a := (List.range 36).toArray.map t
          some (some (s,i,p,fun p => a[p]?.getD false))
        else u
      | _ => u
      (v,ok && decide (workHead u≤31))) (p₀,true)
    (match p,q with
    | some (some (s,i,p,u)), some (some (s',i',p',t)) =>
      ok && (s==s') && (i==i') && (p==p') && (List.range 36).all (fun j => u j==t j)
    | _,_ => false)

example : check=true := by native_decide
