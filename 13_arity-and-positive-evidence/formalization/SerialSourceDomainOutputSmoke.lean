import P13.PhysicalCounting.FleischerJackRawDomainRouter

open P13.Diagnostics P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.TransitionTape DiagnosticColumns

private def badStart : DfaSourceFields := ⟨⟨1,1,1,[false,false]⟩,1⟩
private def emptyAlphabet : DfaSourceFields := ⟨⟨1,0,1,[false]⟩,0⟩
private def badLength : DfaSourceFields := ⟨⟨1,1,1,[false]⟩,0⟩
private def d : Fin 1→Fin 1→Fin 1 := fun _ _ => 0
private def final : Fin 1→Bool := fun _ => false

example : RawWriterWitness domainRoutedDfaWriter (encodeSourceFields badStart) malformedFallbackBits :=
  wrong_domain_on_domain_router (parse_encode_source badStart) (by decide) (by decide)

example : RawWriterWitness domainRoutedDfaWriter (encodeSourceFields emptyAlphabet) malformedFallbackBits :=
  wrong_domain_on_domain_router (parse_encode_source emptyAlphabet) (by decide) (by decide)

example : RawWriterWitness domainRoutedDfaWriter (encodeSourceFields badLength) malformedFallbackBits :=
  wrong_length_on_domain_router (parse_encode_source badLength) (by decide)

example : RawWriterWitness domainRoutedDfaWriter (encodeDfaSource d 0 final)
    (encodeTableFooter (tableFooterOf (by decide : 0<fjStates 1) (FleischerJack.table d 0 final))) :=
  canonical_on_domain_router d 0 final (by decide)
