import P13.PhysicalCounting.FleischerJackValidatedHeaderCall

open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape TwoTrack TwoTrack.WriteOnlyOutput

private def delta : Fin 1→Fin 1→Fin 1 := fun _ _ => 0
private def final : Fin 1→Bool := fun _ => true

-- The physical validator reaches the actual canonical writer, not a
-- dummy accept callback, even with an accepting initial state.
example : RawSourcePreparedAccepts
    (rawSourceValidatorThen (singleChoice fjHeaderAcceptingWriter.machine 2))
    (encodeDfaSource delta 0 final) := by
  obtain ⟨_,_,_,_,_,_,_,h,_⟩ := canonical_source_validated_header_call delta 0 final (by decide)
  exact h
