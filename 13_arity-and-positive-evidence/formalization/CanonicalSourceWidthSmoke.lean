import P13.PhysicalCounting.FleischerJackSourceWidthGate

open P13.Diagnostics.Indexed.PhysicalAdapter DiagnosticColumns
open P11.Complexity.WorkTape TwoTrack TwoTrack.Wide

#guard tableBitWidth 1 == 1
#guard tableBitWidth 2 == 1
#guard tableBitWidth 3 == 2
#guard tableBitWidth 5 == 3

private def loneState : DfaSourceFields := ⟨⟨1,1,1,[false,true]⟩,0⟩

example : ∃ zs : List (Row 128), bankNumbers zs widthLo=1 := by
  let raw := encodeSourceFields loneState
  obtain ⟨t,ws,_,_,j,hRows,hLen,hL,hR,_,_,_,hN,_,hKeep,_,_⟩ :=
    blank_parsed_source_fields_first (parse_encode_source loneState)
  have hn : bankNumbers ws initN=1 := hN
  have hz : bankNumbers ws initZero=0 := hKeep initZero (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,zs,_,_,_,_,_,_,hW,_,_,_⟩ :=
    source_canonical_width_first (listInput raw) j diagnosticOrigin t ws hL hRows
      (by rwa [hLen]) hz (by rw [hn]; decide) (by rw [hn,hLen]; decide)
  rw [hn] at hW
  exact ⟨zs,hW⟩
