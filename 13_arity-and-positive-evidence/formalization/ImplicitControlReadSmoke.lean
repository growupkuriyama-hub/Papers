import P13.PhysicalCounting.ImplicitControlRead

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.Indexed.PhysicalAdapter

private def checkControl (source : ℕ) (expected : Fin 4) : Bool :=
  let width := 3
  let cap := 2+4*width
  let A := controlRead (C:=4) (q:=3) (by decide) 0 1 2
  let x := fun _ : Fin 1 => false
  let t := fun p =>
    if p=1 ∨ p=cap then Counter.marker else if 2≤p ∧ p<cap then
      let col := (p-2)%4
      let v := if col=0 then 0 else if col=1 then source else 7
      Counter.payload (v.testBit ((p-2)/4))
    else blank
  let rec loop (s : Config (ControlReadSize 3 4) 1) (fuel : ℕ) : Bool :=
    match fuel,s with
    | 0,_ => false
    | fuel+1,some (some (p,i,j,t)) =>
      if j>cap then false else if controlReadStop (C:=4) (q:=3) p then
        let ok := fun col v => (List.range width).all (fun r =>
          t (2+4*r+col)==Counter.payload (v.testBit r))
        i.val==1 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
        controlReadTag (C:=4) (q:=3) p==some expected && ok 0 0 && ok 1 source && ok 3 7
      else loop (step A x s 0) fuel
    | _,_ => false
  loop (alignedAt A.initial 1 2 t) 500

example : checkControl 0 0 = true := by native_decide
example : checkControl 2 2 = true := by native_decide
example : checkControl 2 1 = false := by native_decide
example : checkControl 3 3 = true := by native_decide

#check @control_read_first
