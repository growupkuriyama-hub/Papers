import P13.PhysicalCounting.FleischerJackWriterSuccessRoute

open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.TransitionTape DiagnosticColumns
open TwoTrack TwoTrack.WriteOnlyOutput

private def d : Fin 1→Fin 1→Fin 1 := fun _ _ => 0
private def final : Fin 1→Bool := fun _ => false
private def bits := encodeTableFooter (tableFooterOf (by decide : 0<fjStates 1) (FleischerJack.table d 0 final))
private def malformed : DfaSourceFields := ⟨⟨1,1,1,[false]⟩,0⟩
private def M := compileWriter shapeRoutedDfaWriter

private def writes (raw out : List Bool) : Prop :=
  let x := listInput raw
  let start := unboundedStart M.machine
  ∃ as, read (unboundedStep M.machine x) start as=none ∧
    emission (unboundedStep M.machine x) (M.outputAt x) start as=out

example : writes (encodeDfaSource d 0 final) bits := by
  obtain ⟨⟨as,_,hR,hOut⟩,_⟩ := canonical_length_route_writes_target d 0 final (by decide)
  exact ⟨as,hR,hOut⟩

example : writes (encodeSourceFields malformed) malformedFallbackBits := by
  obtain ⟨⟨as,_,hR,hOut⟩,_⟩ := malformed_length_writes_fallback fjHeaderAcceptingWriter
    (parse_encode_source malformed) (by decide)
  exact ⟨as,hR,hOut⟩
