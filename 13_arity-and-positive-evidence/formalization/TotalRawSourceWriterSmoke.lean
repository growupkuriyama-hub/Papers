import P13.PhysicalCounting.FleischerJackTotalRawWriter

open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.TransitionTape DiagnosticColumns
open TwoTrack TwoTrack.WriteOnlyOutput

-- Entirely absent grammar, fewer than four delimiters, and parsed bad cell.
example : RawWriterWitness totalizedDfaWriter [] malformedFallbackBits :=
  totalized_when_missing [] (by decide)
example : RawWriterWitness totalizedDfaWriter [false,true,false,false] malformedFallbackBits :=
  totalized_when_missing _ (by decide)
private def bad : DfaSourceFields := ⟨⟨1,1,1,[true,true]⟩,0⟩
example : RawWriterWitness totalizedDfaWriter (encodeSourceFields bad) malformedFallbackBits :=
  totalized_when_invalid _ (by decide)

-- Both a rejecting and an accepting initial state use the canonical route.
private def delta : Fin 1→Fin 1→Fin 1 := fun _ _ => 0
example (f : Bool) : RawWriterWitness totalizedDfaWriter (encodeDfaSource delta 0 (fun _ => f))
    (encodeTableFooter (tableFooterOf (by decide : 0<fjStates 1)
      (FleischerJack.table delta 0 (fun _ => f)))) :=
  totalized_when_canonical delta 0 _ (by decide)

example : ∃ out, RawWriterWitness totalizedDfaWriter [] out ∧
    ¬Reach (unboundedStep standardDiagnosticMachine (listInput out))
      (unboundedStart standardDiagnosticMachine) none := by
  obtain ⟨out, hW, hT⟩ := totalized_dfa_writer_exact []
  refine ⟨out, hW, fun hp => ?_⟩
  obtain ⟨n,m,hm,d,q,f,hEq,_⟩ := hT.mp hp
  have hP := (parse_source_iff _ _).mpr (encode_source_fields_dfa d q f)
  rw [←hEq] at hP
  contradiction
