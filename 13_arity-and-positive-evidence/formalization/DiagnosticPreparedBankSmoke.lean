import P13.PhysicalCounting.DiagnosticPreparedBank

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload)

private def numericBank := bankPlanEffect prepareBankPlan (shapeNumbers 2 3 1 15 3)

-- An exact regression for several asymmetric registers, using the
-- compiled plan's verified numeric interface rather than reducing the
-- whole fixed-control program in the kernel.
example : numericBank 47=3 ∧ numericBank 60=3458 ∧ numericBank 70=3457 ∧
    numericBank 62=1 ∧ numericBank 71=0 ∧ numericBank 0=0 ∧ numericBank 74=0 ∧ numericBank 80=0 := by
  unfold numericBank
  rw [prepare_bank_values 2 3 1 15 3 (by decide)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def oneRow (p : ℕ) : Symbol :=
  if p=0 ∨ p=5 then marker else if 0<p ∧ p<5 then payload false else blank

-- Actual linked microcode on one four-column row. The work and
-- input heads both return to their original positions.
private def alignedSequenceCheck : Bool :=
  let A := footerIncrement (0 : Fin 4) 1
  let B := eraseColumn (1 : Fin 4) 2
  let P := link A B (secondExit (Wide.exit (C:=4))) (fun _ => B.initial)
  match read (TwoTrack.step P (fun (_ : Fin 1) => false)) (bankAt P.initial 1 0 oneRow)
      (List.replicate 60 0) with
  | some (some (p,i,j,t)) =>
    secondExit (secondExit (Wide.exit (C:=4))) p && i.val==1 && j==0 &&
      t 1==payload false && t 2==payload true && t 3==payload true && t 0==marker && t 5==marker
  | _ => false
#guard alignedSequenceCheck
