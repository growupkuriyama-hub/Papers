import P11.TwoTrackFramedWalk

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open Outgoing

private def bank (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let j := (p-2)%8
    let v : ℕ := if j=1 ∨ j=0 then 0 else if j=2 then 2 else if j=3 ∨ j=7 then 1 else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def aux (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker else Counter.payload (p%3==1)

private def check (good : Bool) (a : Fin 2) : Bool :=
  let A : Fin 2 → Fin 2 → Bool := fun p q => good && p==1 && q==0
  let M := compile framedWalk
  let inp := Wide.graphInput (Wide.graphArc A) 1 0
  let start := encode (framedStart aux (8 : Fin (Wide.graphSize (1 : Fin 2) 0+2)) 1 bank)
  let step := unboundedStep M inp
  let (p,ok) := (List.range 20000).foldl (fun (p,ok) tick =>
    let u := step p a
    let v := match u with
      | some (some (s,i,j,t)) =>
        if tick%72=0 then
          let buf := (List.range 140).toArray.map t
          some (some (s,i,j,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,ok && decide (workHead u≤139))) (start,true)
  match p with
  | some (some (s,_,_,t)) =>
    let seen := match phaseCodec framedSize s with
      | .inl p => framedExit p
      | _ => false
    seen && ok && (List.range 35).all (fun k => t (4*k+2)==(aux k).1 && t (4*k+3)==(aux k).2)
  | _ => false

example : check true 0=true := by native_decide
example : check false 0=false := by native_decide
example : check true 1=false := by native_decide
