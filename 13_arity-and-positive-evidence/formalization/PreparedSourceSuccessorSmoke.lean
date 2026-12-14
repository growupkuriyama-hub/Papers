import P13.PhysicalTerminalSuccessor

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace PreparedSourceSuccessorRegression

private def slots : Fin 6↪Fin 8 :=
  ⟨Fin.castLE (by decide : 6≤8),Fin.castLE_injective (by decide : 6≤8)⟩

private def source : Program 1 2 where
  initial := 0
  action _ obs old a :=
    if obs=.bit true then
      if a=0 then .accept else .next 0 (!old) .right .stay
    else if a=0 then .reject else .next 0 (!old) .right .right

private def physical := compile (physicalSuccessor slots (6 : Fin 8) 1 7 source 0)

private def field (word : ℕ) (J : Fin 2) (col : ℕ) : ℕ :=
  match col with
  | 1 => J.val
  | 2 | 6 => 1
  | 3 | 7 => word
  | _ => 0

private def headField (I : Fin 3) (J : Fin 2) (col : ℕ) : ℕ :=
  match col with
  | 0 => 1
  | 1 => I.val
  | 2 => 3
  | 3 => J.val
  | 4 => 2
  | _ => 0

private def board (word : ℕ) (I : Fin 3) (J : Fin 2) (p : ℕ) : Symbol :=
  if p=0 ∨ p=33 ∨ p=66 then marker
  else if p<33 then payload ((field word J ((p-1)%8)).testBit ((p-1)/8))
  else if p<66 then payload ((headField I J ((p-34)%8)).testBit ((p-34)/8))
  else TwoTrack.blank

private def ctrl {q n : ℕ} : UnboundedState q n→Option (Fin q)
  | some (some (p,_,_,_)) => some p
  | _ => none

private def materialize {q : ℕ} (p : UnboundedState q 1) : UnboundedState q 1 :=
  match p with
  | some (some (s,i,j,t)) =>
    let cells := (List.range 144).toArray.map t
    some (some (s,i,j,fun k => cells[k]?.getD false))
  | p => p

private def run (x : Fin 1→Bool) (a : Fin 2) (tag : Option (Fin (controlSize (SuccessorSize 8 1)))) :
    ℕ→UnboundedState (controlSize (SuccessorSize 8 1)) 1→UnboundedState (controlSize (SuccessorSize 8 1)) 1
  | 0,p => p
  | k+1,p => if ctrl p=tag then p else
    let next := unboundedStep physical x p a
    run x a tag k (if k%64=0 then materialize next else next)

private def trial (input : Bool) (a : Fin 2) (word : ℕ) (I : Fin 3) (J : Fin 2)
    (inst : Instruction 1) (newWord newI newJ : ℕ) : Bool :=
  let t := board word I J
  let old := word.testBit J.val
  let start := encode (preparedSuccessorEntry (q:=1) (1 : Fin 8) (0 : Fin 3) 33 t)
  let endPart :=
    match inst with
    | .next _ _ di dj => observedUpdateEnd slots di dj I 33 t I J
    | _ => postStart slots old inst I 0 t
  let tag := ctrl (encode (physicalSuccessorEnd old inst endPart))
  match run (fun _ => input) a tag 24000 start with
  | some (some (pc,_,_,u)) =>
    some pc==tag &&
      value (List.ofFn (fun r : Fin 4 => u (2*(1+8*r.val+7)+1)))==newWord &&
      value (List.ofFn (fun r : Fin 4 => u (2*(34+8*r.val+1)+1)))==newI &&
      value (List.ofFn (fun r : Fin 4 => u (2*(34+8*r.val+3)+1)))==newJ
  | _ => false

#guard trial true 1 2 1 1 (.next 0 false .right .stay) 0 2 1
#guard trial false 1 2 1 1 (.next 0 false .right .right) 0 2 2
#guard trial true 1 0 2 0 (.next 0 true .right .right) 1 3 0
#guard trial true 0 2 1 1 .accept 2 1 1
#guard trial false 0 2 1 1 .reject 2 1 1
#guard !(trial false 0 2 1 1 .accept 2 1 1)

#check @prepared_live_successor
#check @physical_terminal_successor

end PreparedSourceSuccessorRegression
