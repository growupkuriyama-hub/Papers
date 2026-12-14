import P13.PackedOrdinalStep
import P13.PhysicalBankSource
import P13.PhysicalMaskPower
import P13.PhysicalQuotientBit
import P13.PackedOrdinalArithmetic
import P13.PhysicalTableRead.TwoTrackPackedWriteCommand

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace Paper13PhysicalArithmeticRegression

private def board (C W : ℕ) (v : Fin C→ℕ) (p : ℕ) : Symbol :=
  if p=0 ∨ p=C*W+1 then marker
  else if h : (p-1)%C<C then payload ((v ⟨(p-1)%C,h⟩).testBit ((p-1)/C))
  else TwoTrack.blank

private def pcIs {q n : ℕ} (flag : UnboundedState q n) (x : UnboundedState q n) : Bool :=
  match flag,x with
  | some (some (p,_,_,_)),some (some (q,_,_,_)) => p=q
  | _,_ => false

private def untilPC {q n : ℕ} (M : Program q 1) (x : Fin n→Bool)
    (flag : UnboundedState q n) : ℕ→UnboundedState q n→UnboundedState q n
  | 0,s => s
  | fuel+1,s => if pcIs flag s then s else untilPC M x flag fuel (unboundedStep M x s 0)

private def noinput : Fin 0→Bool := Fin.elim0

private def scratchDiv (v d : ℕ) : ℕ→Symbol :=
  board 5 4 (fun i => if i=0 then d else if i=1 then v else if i=4 then 1 else 0)

private def readColumn (t : ℕ→Bool) (col : Fin 5) : ℕ :=
  value (List.ofFn (fun k : Fin 4 => t (2*(1+5*k.val+col.val)+1)))

private def runDiv : Bool :=
  let t := scratchDiv 11 4
  let flag := encode (driveStart divDriver 4 (0 : Fin 2) 1 t)
  let s := untilPC (compile (drive divDriver)) noinput flag 4000 (encode (driveStart divDriver 0 0 1 t))
  if pcIs flag s then
    match s with
    | some (some (_,_,_,out)) => readColumn out 1==3 && readColumn out 3==2
    | _ => false
  else false

private def runBit (v : ℕ) (f : Bool) : Bool :=
  let t := scratchDiv v 4
  let flag := quotientBitResult (0 : Fin 2) 0 t f
  let s := untilPC (compile quotientBitProgram) noinput flag 5000 (quotientBitEntry 0 0 t)
  pcIs flag s

#guard runDiv
#guard runBit 11 false
#guard runBit 13 true
#guard !(runBit 13 false)
#guard (activeRank (1 : Fin 2) (2 : Fin 4) (1 : Fin 3) (3 : Fin 8)).val == 157

#check @compiled_division
#check @compiled_mask
#check @activeRank_divmod
#check @rankTick_next
#check @rankTick_overrun
#check @compiled_packed_bit
#check @compiled_bank_source_read
#check @P11.Complexity.WorkTape.TwoTrack.Wide.compiled_bitPatch

end Paper13PhysicalArithmeticRegression
