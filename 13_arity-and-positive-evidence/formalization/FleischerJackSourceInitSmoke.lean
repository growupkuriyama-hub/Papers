import P13.PhysicalCounting.FleischerJackSourceInit

open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value)

private def delta : Fin 2→Fin 1→Fin 2 := fun p _ => if p=0 then 1 else 0
private def flags : Fin 2→Bool := fun p => p=1

private theorem stateWidth : tableBitWidth 2=1 :=
  max_eq_left (Length.width_min (show 1<(2:ℕ)^1 by decide))

-- The source was read from the actual whole encoded input, not from
-- supplied header registers. Use a nonzero start-state field.
example : ∃ ws : List (Row 128),
    value (column initStartState ws)=1 ∧ value (column initW ws)=1 ∧
    value (column initM ws)=1 ∧ value (column initN ws)=2 := by
  obtain ⟨_,ws,_,_,_,_,_,_,_,hQ,hW,hM,hN,_,_,_,_⟩ :=
    blank_dfa_source_first delta (1 : Fin 2) flags
  exact ⟨ws,hQ,hW.trans stateWidth,hM,hN⟩

#check @blank_dfa_source_first
