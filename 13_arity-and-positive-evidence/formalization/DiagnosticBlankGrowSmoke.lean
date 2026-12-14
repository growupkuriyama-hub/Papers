import P13.PhysicalCounting.DiagnosticBlankGrow

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack
open TwoTrack.Counter (marker payload)

private def seed (fence : Bool) (p : ℕ) : Symbol :=
  if p=0 ∨ p=7 then marker else if p=4 ∧ fence then blank
  else if p=1 then payload true else if 1≤p ∧ p<7 then payload false else blank
private def x : Fin 1→Bool := fun _ => false

private def plantCheck : Bool :=
  let M := plantFence 3
  match read (TwoTrack.step M x) (bankAt M.initial 1 0 (seed false)) (List.replicate 20 0) with
  | some (some (p,i,j,t)) =>
    secondExit sweepExit p && (i.val==1) && (j==0) && (t 4==blank) &&
    (t 0==marker) && (t 1==payload true) && (t 7==marker)
  | _ => false

private def growCheck : Bool :=
  let M := growLoop 3 2
  match read (TwoTrack.step M x) (bankAt M.initial 1 0 (seed true)) (List.replicate 200 0) with
  | some (some (p,i,j,t)) =>
    growStop 3 2 p && (i.val==1) && (j==4) && (t 4==blank) &&
    (t 0==marker) && (t 1==payload true) && (t 2==payload true) &&
    (t 7==payload false) && (t 12==payload false) && (t 13==marker) && (t 14==blank)
  | _ => false

#guard plantCheck
#guard growCheck
