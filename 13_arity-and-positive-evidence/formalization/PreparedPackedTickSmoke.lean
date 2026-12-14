import P13.PhysicalPreparedTick

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace PreparedPackedTickRegression
private def dataValue (v : ℕ) (slot : ℕ) : ℕ :=
  match slot with
  | 2 => 1
  | 3 | 7 => v
  | 6 => 1
  | _ => 0

private def indexValue (slot : ℕ) : ℕ :=
  match slot with
  | 0 | 1 => 1
  | 2 => 3
  | 4 => 2
  | _ => 0

private def board (v p : ℕ) : Symbol :=
  if p=0 ∨ p=33 ∨ p=58 then marker
  else if p<33 then payload ((dataValue v ((p-1)%8)).testBit ((p-1)/8))
  else if p<58 then payload ((indexValue ((p-34)%6)).testBit ((p-34)/6))
  else TwoTrack.blank

private def ctrl {q n : ℕ} : UnboundedState q n→Option (Fin q)
  | some (some (pc,_,_,_)) => some pc
  | _ => none

private def runUntil {q n : ℕ} (M : Program q 1) (input : Fin n→Bool) (tag : Option (Fin q)) :
    ℕ→UnboundedState q n→UnboundedState q n
  | 0,p => p
  | fuel+1,p => if ctrl p=tag then p else runUntil M input tag fuel (unboundedStep M input p 0)

private def testTick (word : ℕ) (wanted : Bool) (expect : ℕ) : Bool :=
  let t := board word
  let tag := ctrl (preparedEnd .right (0 : Fin 3) 33 t)
  let state := runUntil (compile (preparedTick wanted .right .right)) (fun (_ : Fin 1) => false)
    tag 20000 (preparedStart 0 0 t)
  match state with
  | some (some (pc,_,_,bits)) =>
    (some pc==tag) &&
    (value (List.ofFn (fun r : Fin 4 => bits (2*(1+8*r.val+7)+1)))==expect) &&
    (value (List.ofFn (fun r : Fin 4 => bits (2*(34+6*r.val+1)+1)))==2) &&
    (value (List.ofFn (fun r : Fin 4 => bits (2*(34+6*r.val+3)+1)))==1)
  | _ => false

#guard testTick 1 false 0
#guard testTick 0 true 1
#guard !(testTick 1 false 1)
#check @compiled_prepared_active_tick

end PreparedPackedTickRegression
