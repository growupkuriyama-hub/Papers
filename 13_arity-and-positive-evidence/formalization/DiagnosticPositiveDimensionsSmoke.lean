import P13.PhysicalCounting.DiagnosticPositiveDimensions

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack
open TwoTrack.Counter (marker payload)

private def call : Source 1 2 := ⟨0,fun _ _ _ _ => .accept⟩
private def dims := positiveDimensionsThen (1 : Fin 5) 2 3 0 4 call
private def tape (n m w : Bool) (p : ℕ) : Symbol :=
  if p=0 ∨ p=6 then marker
  else if p≤5 then payload (if p=2 then n else if p=3 then m else if p=4 then w else false)
  else blank

private def accepted (n m w : Bool) : Bool :=
  let x : Fin 0→Bool := fun i => Fin.elim0 i
  let start := some (some (dims.initial,0,1,tape n m w))
  match read (TwoTrack.step dims x) start (List.replicate 512 0) with
  | none => true
  | _ => false

#guard accepted true true true
#guard !(accepted false true true)
#guard !(accepted true false true)
#guard !(accepted true true false)
