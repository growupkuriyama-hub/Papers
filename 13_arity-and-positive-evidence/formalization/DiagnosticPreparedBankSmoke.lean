import P13.PhysicalCounting.DiagnosticPreparedBank

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack
open TwoTrack.Counter (marker payload)

private def prepared (p : ℕ) : Symbol :=
  if p=0 ∨ p=257 then marker else if 0<p ∧ p<257 then payload false else blank

-- Two physical rows; an increment, a copy, and a decrement through
-- the actual sequence program. The two heads and both labels survive.
private def alignedSequenceCheck : Bool :=
  let P := bankPlan [.inc 45,.copy 45 46,.inc 46,.dec 45]
  match read (TwoTrack.step P.source (fun (_ : Fin 1) => false)) (bankAt P.source.initial 1 0 prepared)
      (List.replicate 4200 0) with
  | some (some (p,i,j,t)) =>
    P.exit p && i.val==1 && j==0 && t 46==payload false && t 47==payload false &&
      t 174==payload false && t 175==payload true && t 0==marker && t 257==marker
  | _ => false

private def numericBank := bankPlanEffect prepareBankPlan (shapeNumbers 2 3 1 15 3)
#guard numericBank 47 == 3
#guard numericBank 60 == 3458
#guard numericBank 70 == 3457
#guard numericBank 62 == 1 && numericBank 71 == 0
#guard numericBank 0 == 0 && numericBank 74 == 0 && numericBank 80 == 0
#guard alignedSequenceCheck
