import P13.PhysicalCounting.DiagnosticMarkInvariant

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack
open TwoTrack.Counter (marker payload)

private def fixture (tag₂ : Bool) (v : ℕ) : Symbol :=
  match v with
  | 0 => marker
  | 1 => payload true
  | 2 => payload true
  | 3 => payload false
  | 4 => payload false
  | 5 => payload tag₂
  | 6 => payload true
  | 7 => blank
  | 8 => payload true
  | 9 => marker
  | _ => blank

private def seenSecond : Bool :=
  let M := rowMarkProgram 3
  match read (TwoTrack.step M (fun (_ : Fin 1) => false)) (bankAt M.initial 1 1 (fixture false))
      (List.replicate 7 0) with
  | some (some (p,i,j,t)) =>
    (p.val==2) && (i.val==1) && (j==5) && (t 5==payload true) &&
      (t 4==payload false) && (t 6==payload true) && (t 7==blank)
  | _ => false

private def stopAtFence : Bool :=
  let M := rowMarkProgram 3
  match read (TwoTrack.step M (fun (_ : Fin 1) => false)) (bankAt M.initial 1 1 (fixture true))
      (List.replicate 11 0) with
  | some (some (p,i,j,t)) =>
    (p.val==3) && (i.val==1) && (j==7) && (t 7==blank) && (t 8==payload true)
  | _ => false

#guard seenSecond
#guard stopAtFence
