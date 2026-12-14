import P13.PhysicalHeadMove
import P13.PhysicalBankReadWrite
import P13.PhysicalControlOrdinal
import P13.PhysicalSourceDispatch
import P13.PhysicalControlFrames

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack
open TwoTrack.Counter (marker payload value)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace Paper13PhysicalUpdateRegression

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

private def runTo {q : ℕ} (M : Program q 1) (f : Option (Fin q)) :
    ℕ→UnboundedState q 0→UnboundedState q 0
  | 0,p => p
  | k+1,p => if control p=f then p else runTo M f k (unboundedStep M Fin.elim0 p 0)

private def exercise (j v : ℕ) (wanted : Bool) (expect : ℕ) : Bool :=
  let t := board j v
  let tag := control (readWriteEnd wanted (0 : Fin 2) 0 t)
  let out := runTo (compile (bankReadWrite wanted)) tag 16000 (readWriteStart 0 0 t)
  match out with
  | some (some (pc,_,_,stored)) =>
    (some pc==tag) &&
      (value (List.ofFn (fun r : Fin 4 => stored (2*(1+8*r.val+7)+1)))==expect)
  | _ => false

#guard exercise 1 7 false 5
#guard exercise 1 4 true 6
#guard exercise 1 4 false 4

#check @compiled_bank_read_write
#check @compile_control_decode
#check @invalid_control_until
#check @compiled_source_dispatch
#check @compiledFrame

end Paper13PhysicalUpdateRegression
#check @P13.Diagnostics.Indexed.PhysicalAdapter.compiled_head_move
