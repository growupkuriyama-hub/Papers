import P13.PhysicalCounting.DiagnosticZeroRow

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack
open TwoTrack.Counter (marker payload)

private def seedTape (p : ℕ) : Symbol :=
  if p=1 ∨ p=5 then marker else if p=2 then payload true
  else if p=3 ∨ p=4 then payload false else blank

private def afterRow : Option Bool :=
  match read (TwoTrack.step (appendRowProgram 3) (n:=1) (fun _ => false))
      (appendRowAt (C:=3) 0 1 5 seedTape) (List.replicate 4 0) with
  | some (some (pc,i,j,t)) =>
    some (appendRowExit pc && (i.val==1) && (j==8) &&
      (t 1==marker) && (t 2==payload true) && (t 5==payload false) &&
      (t 6==payload false) && (t 7==payload false) && (t 8==marker) && (t 9==blank))
  | _ => none

#guard afterRow == some true
