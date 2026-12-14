import P13.PhysicalObservedDispatch

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace ObservedDispatchRegression

private def source : Program 1 2 where
  initial := 0
  action _ obs old a :=
    if obs=.bit true ∧ old=true ∧ a=1 then .next 0 false .stay .stay else .reject

private def physical := compile (observedDispatch (6 : Fin 8) 1 7 source 0)

private def field (word col : ℕ) : ℕ :=
  match col with
  | 1 | 2 | 6 => 1
  | 3 | 7 => word
  | _ => 0

private def headField (col : ℕ) : ℕ := if col=1 then 1 else 0

private def board (word p : ℕ) : Symbol :=
  if p=0 ∨ p=33 ∨ p=66 then marker
  else if p<33 then payload ((field word ((p-1)%8)).testBit ((p-1)/8))
  else if p<66 then payload ((headField ((p-34)%8)).testBit ((p-34)/8))
  else TwoTrack.blank

private def ctrl {q n : ℕ} : UnboundedState q n→Option (Fin q)
  | some (some (p,_,_,_)) => some p
  | _ => none

private def run (x : Fin 1→Bool) (a : Fin 2) (tag : Option (Fin (controlSize (ObservedDispatchSize 8 1)))) :
    ℕ→UnboundedState (controlSize (ObservedDispatchSize 8 1)) 1→
      UnboundedState (controlSize (ObservedDispatchSize 8 1)) 1
  | 0,p => p
  | k+1,p => if ctrl p=tag then p else run x a tag k (unboundedStep physical x p a)

private def trial (input : Bool) (a : Fin 2) (word : ℕ) (inst : Instruction 1) (old : Bool) : Bool :=
  let t := board word
  let start := encode (mapConfig leftPC (mapConfig leftPC (mapConfig leftPC
    (lookupStart (1 : Fin 8) (0 : Fin 3) 34 t))))
  let finish := encode (observedDispatchOutcome (C:=8) inst old (1 : Fin 3) 0 t)
  let tag := ctrl finish
  match run (fun _ => input) a tag 18000 start with
  | some (some (pc,I,j,u)) =>
    some pc==tag && I.val==1 && j==2 &&
      value (List.ofFn (fun r : Fin 4 => u (2*(1+8*r.val+2)+1)))==2 &&
      value (List.ofFn (fun r : Fin 4 => u (2*(1+8*r.val+7)+1)))==word
  | _ => false

#guard trial true 1 2 (.next 0 false .stay .stay) true
#guard trial false 1 2 .reject true
#guard trial true 0 2 .reject true
#guard trial true 1 0 .reject false
#guard !(trial false 1 2 (.next 0 false .stay .stay) true)

#check @observed_dispatch_first
#check @read_both_first

end ObservedDispatchRegression
