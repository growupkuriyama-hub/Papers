import P13.PhysicalCounting.FleischerJackRawSourceFields

open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape TwoTrack TwoTrack.Wide
open DiagnosticColumns

private def allZeroFields : DfaSourceFields := ⟨⟨0,0,0,[]⟩,0⟩
private def raw : List Bool := [false,false,false,false]

#guard (parseSourceFields raw == some allZeroFields)
#guard (!(validateSourceFields raw).isSome)
#guard (!(parseSourceFields [false,false,false]).isSome)

example : ∃ (t : ℕ→Symbol) (as : List (Fin 1))
    (p : Fin (virtualControls blankDfaSource)) (j : Fin (raw.length+2)),
    FirstExit blankDfaSource (listInput raw) blankDfaSourceExit
      (initial blankDfaSource) as (bankAt p j diagnosticOrigin t) := by
  obtain ⟨t,ws,as,p,j,_,_,_,_,_,_,_,_,_,_,h,_⟩ :=
    blank_parsed_source_fields_first (raw:=raw) (B:=allZeroFields) (by decide)
  exact ⟨t,as,p,j,h⟩
