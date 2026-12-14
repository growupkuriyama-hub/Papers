import P13.PhysicalCounting.DiagnosticCellSweep

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload)

private def sel : Fin 4↪Fin 7 := Fin.castLEEmb (by decide)

private theorem sel_out (i : Fin 7) (hi : 4 ≤ i.val) : i∉Set.range sel := by
  rintro ⟨j,hj⟩
  have hv := congrArg Fin.val hj
  change j.val=i.val at hv
  have := j.isLt
  omega

private def L : SweepLayout 7 :=
  ⟨sel,4,5,6,sel_out _ (by decide),sel_out _ (by decide),sel_out _ (by decide),by decide,by decide⟩
private def D := sweepDriver L

private def tape (count p : ℕ) : Symbol :=
  if p=0 ∨ p=22 then marker
  else if p≤21 then
    let c := (p-1)%7
    let r := (p-1)/7
    payload ((if c=4 then count else if c=5 then 3 else if c=6 then 2
      else if c=0 then 0 else 7).testBit r)
  else blank

private def run (x : Fin 4→Bool) (fuel : ℕ) (q : Config (11*Wide.size 7) 4) : Config (11*Wide.size 7) 4 :=
  match fuel with
  | 0 => q
  | f+1 => if atExit (nodeExit sweepStop) q then q else run x f (TwoTrack.step (drive D) x q 0)

private def report (a b count : ℕ) : Option (Bool×ℕ) :=
  let x : Fin 4→Bool := fun p => if p.val<2 then a.testBit p.val else b.testBit (p.val-2)
  match run x 2450 (driveStart D 0 1 1 (tape count)) with
  | some (some (pc,i,j,u)) =>
    if nodeExit sweepStop pc && j=1 && u 0=marker && u 22=marker &&
      (List.range 3).all (fun r => u (7*r+6)=payload ((3:ℕ).testBit r) &&
        u (7*r+7)=payload ((2:ℕ).testBit r))
    then some (sweepFlag pc,i.val) else none
  | _ => none

#guard report 1 2 2 == some (true,5)
#guard report 2 3 2 == some (false,5)
#guard report 3 2 2 == some (false,3)
#guard report 3 3 0 == some (true,1)
