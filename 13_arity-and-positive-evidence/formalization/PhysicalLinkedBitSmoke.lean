import P13.PhysicalBankBit

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack
open TwoTrack.Counter (marker payload value)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace Paper13LinkedBitRegression

private def initValue (j v : ℕ) (slot : ℕ) : ℕ :=
  match slot with
  | 1 => j
  | 2 => 1
  | 3 => v
  | 4 => 15
  | 6 => 1
  | 7 => v
  | _ => 0

private def board (j v p : ℕ) : Symbol :=
  if p=0 ∨ p=33 then marker
  else if p<33 then payload ((initValue j v ((p-1)%8)).testBit ((p-1)/8))
  else TwoTrack.blank

private def control {q n : ℕ} : UnboundedState q n→Option (Fin q)
  | some (some (pc,_,_,_)) => some pc
  | _ => none

private def runTo {q : ℕ} (M : Program q 1) (f g : Option (Fin q)) :
    ℕ→UnboundedState q 0→UnboundedState q 0
  | 0,p => p
  | k+1,p => if control p=f ∨ control p=g then p else runTo M f g k (unboundedStep M Fin.elim0 p 0)

private def exercise (j v : ℕ) (f : Bool) : Bool :=
  let t := board j v
  let expected := control (bankBitEnd (0 : Fin 2) 0 t f)
  let other := control (bankBitEnd (0 : Fin 2) 0 t (!f))
  let out := runTo (compile bankBit) expected other 12000 (bankBitStart 0 0 t)
  match out with
  | some (some (pc,_,_,stored)) =>
    (some pc==expected) &&
      (value (List.ofFn (fun i : Fin 4 => stored (2*(1+8*i.val+7)+1)))==v)
  | _ => false

#guard exercise 1 7 true
#guard exercise 1 4 false
#guard !(exercise 1 7 false)
#check @compiled_lift_until
#check @compiled_column_probe
#check @bitMath_replay
#check @compiled_bank_bit

end Paper13LinkedBitRegression
