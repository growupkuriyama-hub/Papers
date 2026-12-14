import P13.PhysicalCounting.DiagnosticClosedInterval

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload)

private def D := intervalDriver (0 : Fin 4) 1 2 3

private def tape (lo hi arg p : ℕ) : Symbol :=
  if p=0 ∨ p=13 then marker
  else if p≤12 then
    let c := (p-1)%4
    let row := (p-1)/4
    payload (if c=0 then lo.testBit row else if c=1 then hi.testBit row
      else if c=2 then arg.testBit row else true)
  else blank

private def run (fuel : ℕ) (q : Config (6*Wide.size 4) 0) : Config (6*Wide.size 4) 0 :=
  match fuel with
  | 0 => q
  | f+1 => if atExit (nodeExit intervalStop) q then q else
      run f (TwoTrack.step (drive D) (fun i => Fin.elim0 i) q 0)

private def verdict (lo hi arg : ℕ) : Option Bool :=
  match run 300 (driveStart D 0 0 1 (tape lo hi arg)) with
  | some (some (pc,i,j,u)) =>
    if nodeExit intervalStop pc && i.val=0 && j=1 && u 0=marker && u 13=marker
    then some (intervalFlag pc) else none
  | _ => none

#guard verdict 2 5 1 == some false
#guard verdict 2 5 2 == some true
#guard verdict 2 5 5 == some true
#guard verdict 2 5 6 == some false
#guard verdict 3 3 3 == some true
#guard verdict 4 2 3 == some false
