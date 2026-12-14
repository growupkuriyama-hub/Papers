import P13.PhysicalCounting.ImplicitGraphObservation

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.Indexed.PhysicalAdapter

private def checkObservation (goal : ℕ) (expected : InputSymbol) : Bool :=
  let r := taggedObservation (0 : Fin 4) 1 2
  let x := fun i : Fin 2 => i.val==1
  let cap := 2+4*3
  let tape := fun p =>
    if p=1 ∨ p=cap then Counter.marker else
    if 2≤p && p<cap then
      let v := if (p-2)%4=1 then goal else if (p-2)%4=3 then 3 else 0
      Counter.payload (v.testBit ((p-2)/4))
    else blank
  let rec loop (s : Config (TaggedObservationWidth 4) 2) (fuel : ℕ) : Bool :=
    match fuel,s with
    | 0,_ => false
    | fuel+1,some (some (p,i,j,t)) =>
      if j>cap then false else
      if taggedObservationExit (C:=4) p then
        let ok := fun col v => (List.range 3).all (fun bit => t (2+4*bit+col)==Counter.payload (v.testBit bit))
        i.val==0 && j==2 && taggedObservationTag (C:=4) p==Counter.symbolPC expected &&
        t 1==Counter.marker && t cap==Counter.marker && ok 0 0 && ok 1 goal && ok 3 3
      else loop (step r x s 0) fuel
    | _,_ => false
  loop (alignedAt r.initial 2 2 tape) 350

example : checkObservation 0 .leftEnd=true := by native_decide
example : checkObservation 1 (.bit false)=true := by native_decide
example : checkObservation 2 (.bit true)=true := by native_decide
example : checkObservation 3 .rightEnd=true := by native_decide
example : checkObservation 2 (.bit false)=false := by native_decide

#check @tagged_observation_first
