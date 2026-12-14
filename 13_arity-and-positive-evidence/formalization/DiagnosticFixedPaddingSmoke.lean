import P13.PhysicalCounting.DiagnosticBlankPrefix

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack
open TwoTrack.Counter (marker payload)

private def tape (p : ℕ) : Symbol :=
  if p=2 ∨ p=6 then marker else if p=3 then payload true
  else if p=4 ∨ p=5 then payload false else blank

private def bitStream : Fin 1→Bool := fun _ => false
private def final : Bool :=
  let M := alignedPadding 3 2
  match read (TwoTrack.step M bitStream) (bankAt M.initial 1 2 tape) (List.replicate 28 0) with
  | some (some (p,i,j,t)) =>
    secondExit sweepExit p && (i.val==1) && (j==2) && (t 2==marker) &&
    (t 3==payload true) && (List.range 6).all (fun h => t (6+h)==payload false) &&
    (t 12==marker) && (t 13==blank)
  | _ => false
#guard final

-- A blank scratch separator inside the tape is not a true delimiter.
private def scratchTape (p : ℕ) : Symbol := if p=2 ∨ p=7 then marker else blank
private def rightThroughScratch : Bool :=
  match read (TwoTrack.step (markerSweep true) bitStream) (sweepAt 0 1 2 scratchTape)
      (List.replicate 6 0) with
  | some (some (p,i,j,_)) => sweepExit p && (i.val==1) && (j==7)
  | _ => false
#guard rightThroughScratch
