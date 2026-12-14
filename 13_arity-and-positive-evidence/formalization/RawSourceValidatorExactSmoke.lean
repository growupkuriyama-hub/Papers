import P13.PhysicalCounting.FleischerJackSourceValidatorExact

open P13.Diagnostics.Indexed.PhysicalAdapter

private def good : DfaSourceFields := ⟨⟨1,1,1,[false,true]⟩,0⟩

example : RawSourcePreparedAccepts rawSourceValidator (encodeSourceFields good) := by
  rw [raw_source_validator_accepts_exact]
  decide

-- Correct payload length and legal values do not excuse noncanonical width.
example : ¬RawSourcePreparedAccepts rawSourceValidator
    (encodeSourceFields ⟨⟨1,1,2,[false,false,true]⟩,0⟩) := by
  rw [raw_source_validator_accepts_exact]
  decide

example : ¬RawSourcePreparedAccepts rawSourceValidator (encodeSourceFields {good with start := 1}) := by
  rw [raw_source_validator_accepts_exact]
  decide

example : ¬RawSourcePreparedAccepts rawSourceValidator
    (encodeSourceFields ⟨⟨1,1,1,[true,false]⟩,0⟩) := by
  rw [raw_source_validator_accepts_exact]
  decide

example : ¬RawSourcePreparedAccepts rawSourceValidator [false,true,false,false] :=
  raw_source_validator_rejects_missing sourceAcceptVerdict (by decide)
