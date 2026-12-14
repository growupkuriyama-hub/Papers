import P13.PhysicalCounting.DiagnosticBlankFooter
import P13.PhysicalCounting.DiagnosticFooterSyntax

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack
open TwoTrack.Counter (marker payload)

private def smallTape (p : ℕ) : Symbol :=
  if p=0 ∨ p=7 then marker
  else if p=3 then payload true
  else if 0<p ∧ p<7 then payload false else blank

private def checkField : Bool :=
  let M := footerField (0 : Fin 3) (1 : Fin 3)
  let x : Fin 4→Bool := fun j => 2≤j.val
  match read (TwoTrack.step M x) (bankAt M.initial 5 0 smallTape) (List.replicate 100 0) with
  | some (some (p,i,j,t)) =>
    footerFieldStop 3 p && (i.val==2) && (j==0) && (t 2==payload false) &&
      (t 5==payload true) && (t 3==payload true) && (t 0==marker) && (t 7==marker)
  | _ => false
#guard checkField

private def rejectsWithoutSeparator : Bool :=
  let M := footerField (0 : Fin 3) (1 : Fin 3)
  let x : Fin 2→Bool := fun _ => true
  match read (TwoTrack.step M x) (bankAt M.initial 3 0 smallTape) (List.replicate 100 0) with
  | some none => true
  | _ => false

#guard rejectsWithoutSeparator
#guard !(parseTableFooter [false,true,false,true]).isSome
#guard (parseTableFooter [false,false,true,false]).isSome
#check @blank_footer_returns_iff_three_zeros
