import P13.PhysicalDispatchOutcomes

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace DispatchTickRegression

private def action (s : Fin 2) (u : InputSymbol) (old : Bool) (a : Fin 2) : Instruction 2 :=
  if s=1 then (if a=0 then .accept else .reject)
  else .next 1 (if a=0 then !old else (u == .bit true)) .right .right

private def source : Program 2 2 := ⟨0,action⟩
private def physical := compile (dispatchTick source)
private def input (_ : Fin 1) : Bool := true

private def dataField (old : Bool) (k : ℕ) : ℕ :=
  if k=2 || k=6 then 1 else if k=3 || k=7 then (if old then 1 else 0) else 0

private def headField (j : ℕ) : ℕ :=
  match j with
  | 0 | 1 => 1
  | 2 => 3
  | 4 => 2
  | _ => 0

private def board (old : Bool) (p : ℕ) : Symbol :=
  if p=0 ∨ p=33 ∨ p=58 then marker
  else if p<33 then payload ((dataField old ((p-1)%8)).testBit ((p-1)/8))
  else if p<58 then payload ((headField ((p-34)%6)).testBit ((p-34)/6))
  else TwoTrack.blank

private def reg (t : ℕ→Bool) (p C c : ℕ) : ℕ :=
  value (List.ofFn (fun r : Fin 4 => t (2*(p+C*r.val+c)+1)))

private def ctrl {q n : ℕ} : UnboundedState q n→Option (Fin q)
  | some (some (p,_,_,_)) => some p
  | _ => none

private def run (choice : Fin 2) (tag : Option (Fin (controlSize (DispatchTickSize 2)))) :
    ℕ→UnboundedState (controlSize (DispatchTickSize 2)) 1→UnboundedState (controlSize (DispatchTickSize 2)) 1
  | 0,p => p
  | k+1,p => if ctrl p=tag then p else run choice tag k (unboundedStep physical input p choice)

private def expected (inst : Instruction 2) (old : Bool) : UnboundedState (controlSize (DispatchTickSize 2)) 1 :=
  let t := board old
  let endCfg :=
    match inst with
    | .next _ _ di dj => checkedOutcome di dj (0 : Fin 3) 33 t (1 : Fin 3) (0 : Fin 2)
    | _ => checkedEntry (0 : Fin 3) 0 t
  encode (mapConfig rightPC (mapConfig (framePC (actionTag inst)) endCfg))

private def trial (s : Fin 2) (a : Fin 2) (old : Bool) (inst : Instruction 2) (word I J : ℕ) : Bool :=
  let t := board old
  let tag := ctrl (expected inst old)
  let start := encode (mapConfig leftPC (actionEntry s (.bit true) old (0 : Fin 3) 1 t))
  match run a tag 20000 start with
  | some (some (pc,_,_,bits)) =>
    some pc==tag && reg bits 1 8 7==word && reg bits 34 6 1==I && reg bits 34 6 3==J
  | _ => false

#guard trial 0 0 true (.next 1 false .right .right) 0 2 1
#guard trial 0 1 false (.next 1 true .right .right) 1 2 1
#guard trial 1 0 true .accept 1 1 0
#guard trial 1 1 false .reject 0 1 0
#guard !(trial 1 0 true .reject 1 1 0)

#check @compiled_dispatched_next
#check @compiled_dispatched_terminal

end DispatchTickRegression
