import P13.PhysicalCounting.FleischerJackRawTransitionSweep
import P13.PhysicalCounting.FleischerJackSourceDomain

open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape TwoTrack TwoTrack.Wide

private def flagTrue : DfaSourceFields := ⟨⟨1,1,1,[false,true]⟩,0⟩
private def outOfRange : DfaSourceFields := ⟨⟨1,1,1,[true,false]⟩,0⟩

-- The one-bit true final flag would be an invalid transition, but
-- the transition sweep must not consume it.
example : CellsFrom (listInput (encodeSourceFields flagTrue)) 1 1 0 1 :=
  (raw_source_transition_cells_exact (parse_encode_source flagTrue) (by decide) (by decide)).mpr (by decide)

example : ¬CellsFrom (listInput (encodeSourceFields outOfRange)) 1 1 0 1 :=
  fun h => (by decide : ¬FooterCellsInRange outOfRange.table)
    ((raw_source_transition_cells_exact (parse_encode_source outOfRange) (by decide) (by decide)).mp h)

-- Equality with the declared state count fails the strict comparison.
example (ws : List (Row 128)) (h : bankNumbers ws initStartState=bankNumbers ws initN) :
    (evaluate .subtract initN widthScratch false
      (evaluate .copy initStartState widthScratch false ws).2).1≠true :=
  fun hh => by
    have he : bankNumbers ws initStartState<bankNumbers ws initN :=
      (vertex_borrow_iff initN initStartState widthScratch (by decide) ws).mp hh
    rw [h] at he
    exact (Nat.lt_irrefl _) he
