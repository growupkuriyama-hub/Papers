import P13.PhysicalCounting.DiagnosticShapeCheck

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack
open TwoTrack.Counter (marker payload)

-- Four columns, twice; accumulator 0, repeated-addition count 1,
-- addend 2 in the high row. The call must preserve the addend.
private def prepared (p : ℕ) : Symbol :=
  if p=0 ∨ p=9 then marker else if p=2 ∨ p=7 then payload true
  else if 0<p ∧ p<9 then payload false else blank

private def productCheck : Bool :=
  let P := alignedProduct (0 : Fin 4) 1 2 3
  match read (TwoTrack.step P (fun (_ : Fin 1) => false)) (bankAt P.initial 1 0 prepared)
      (List.replicate 140 0) with
  | some (some (p,i,j,t)) =>
    alignedProductExit 4 p && (i.val==1) && (j==0) && (t 4==payload false) &&
    (t 8==payload true) && (t 7==payload true) && (t 0==marker) && (t 9==marker)
  | _ => false
#guard productCheck
