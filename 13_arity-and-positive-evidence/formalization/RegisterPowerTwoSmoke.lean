import P13.PhysicalCounting.RegisterPowerTwo

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.Indexed.PhysicalAdapter

private def cols : Fin 3↪Fin 5 := ⟨![0,1,2],by decide⟩

private def powerCheck (w e answer : ℕ) : Bool :=
  let cap := 2+5*w
  let before := fun p =>
    if p=1 ∨ p=cap then Counter.marker
    else if 2≤p ∧ p<cap then
      let k := (p-2)%5
      let v := if k=1 then e else if k=2 then 1 else if k=4 then 11 else 0
      Counter.payload (v.testBit ((p-2)/5))
    else blank
  let A := powerTwo cols
  let x := fun _ : Fin 1 => false
  let rec loop (s : Config A.control 1) (k : ℕ) : Bool :=
    match k,s with
    | 0,_ => false
    | k+1,some (some (p,i,j,t)) =>
      if j>cap then false else if A.stop p then
        (i.val==2) && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
        (List.range w).all (fun row => t (2+5*row)==Counter.payload false &&
          t (2+5*row+2)==Counter.payload (answer.testBit row) &&
          t (2+5*row+4)==Counter.payload ((11:ℕ).testBit row))
      else loop (step A.code x s 0) k
    | _,_ => false
  loop (alignedAt A.code.initial 2 2 before) ((2*e+1)*(4*(5*w)+3)+1)

example : powerCheck 1 0 1=true := by native_decide
example : powerCheck 4 1 2=true := by native_decide
example : powerCheck 4 3 8=true := by native_decide
example : powerCheck 4 3 7=false := by native_decide

#check @power_two_first
