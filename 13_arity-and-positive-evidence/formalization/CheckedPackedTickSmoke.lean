import P13.PhysicalCheckedTick

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace CheckedPackedTickRegression

private def wordField (slot : ℕ) : ℕ :=
  if slot=2 || slot=6 then 1 else 0

private def headField (I J slot : ℕ) : ℕ :=
  match slot with
  | 0 => 1
  | 1 => I
  | 2 => 3
  | 3 => J
  | 4 => 2
  | _ => 0

private def board (I J p : ℕ) : Symbol :=
  if p=0 ∨ p=33 ∨ p=58 then marker
  else if p<33 then payload ((wordField ((p-1)%8)).testBit ((p-1)/8))
  else if p<58 then payload ((headField I J ((p-34)%6)).testBit ((p-34)/6))
  else TwoTrack.blank

private def ctrl {q n : ℕ} : UnboundedState q n→Option (Fin q)
  | some (some (pc,_,_,_)) => some pc
  | _ => none

private def run {q n : ℕ} (M : Program q 1) (input : Fin n→Bool) (tag : Option (Fin q)) :
    ℕ→UnboundedState q n→UnboundedState q n
  | 0,p => p
  | fuel+1,p => if ctrl p=tag then p else run M input tag fuel (unboundedStep M input p 0)

private def test (di dj : Direction) (I : Fin 3) (J : Fin 2) (expectI expectJ : ℕ) : Bool :=
  let t := board I.val J.val
  let tag := ctrl (checkedTickEnd di dj (0 : Fin 3) 33 t I J)
  let state := run (compile (checkedTick true di dj)) (fun (_ : Fin 1) => false)
    tag 20000 (preparedStart 0 0 t)
  match state with
  | some (some (pc,_,_,bits)) =>
    (some pc==tag) &&
    (value (List.ofFn (fun r : Fin 4 => bits (2*(34+6*r.val+1)+1)))==expectI) &&
    (value (List.ofFn (fun r : Fin 4 => bits (2*(34+6*r.val+3)+1)))==expectJ)
  | _ => false

-- Original input already on the right marker. Its overrun must
-- not start the otherwise valid right move of the recorded work head.
#guard test .right .right 2 0 3 0
#guard !(test .right .right 2 0 3 1)

-- A valid first move and an invalid second move use a different exit.
#guard test .right .left 1 0 2 15
#guard test .right .right 1 0 2 1
#check @compiled_checked_active_tick

end CheckedPackedTickRegression
