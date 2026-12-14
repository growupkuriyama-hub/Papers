import P13.PhysicalCounting.FleischerJackRawSourceShape

open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape TwoTrack TwoTrack.Wide

-- Out-of-range start and noncanonical zero width must still be
-- decoded and arithmetically prepared: no validation is smuggled in.
private def malformed : DfaSourceFields := ⟨⟨2,3,0,[true,false,true]⟩,5⟩

example : (encodeSourceFields malformed).length=17 :=
  encode_source_fields_length malformed

example : ∃ ws : List (Row 128), bankNumbers ws initStartState=5 ∧
    bankNumbers ws payloadLenCol=0 ∧ bankNumbers ws sourceFullPayload=2 := by
  obtain ⟨_,ws,_,_,_,_,_,_,_,hq,_,_,_,_,hp,hf,_,_,_,_⟩ :=
    blank_source_shape_first (parse_encode_source malformed)
  exact ⟨ws,hq,hp,hf⟩
