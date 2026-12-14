import P13.PhysicalCounting.FleischerJackPreparedContinuation

open P13.Diagnostics.Indexed.PhysicalAdapter DiagnosticColumns
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput

private def delta : Fin 1→Fin 1→Fin 1 := fun _ _ => 0
private def final : Fin 1→Bool := fun _ => true

example : ∃ (t : ℕ→Symbol) (j : Fin ((encodeDfaSource delta 0 final).length+2)) (as : List (Fin 1)),
    let M := compileWriter fjHeaderAcceptingWriter
    let x := dfaSourceInput delta 0 final
    let start := encode (bankAt fjHeaderAcceptingWriter.machine.initial j diagnosticOrigin t)
    read (unboundedStep M.machine x) start as=none ∧
    emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits := by
  obtain ⟨t,ws,_,_,j,hRows,hLen,hL,hR,hPC,hW,hM,hN,_,hKeep,_,_⟩ :=
    blank_dfa_source_first delta 0 final
  have hz : bankNumbers ws initZero=0 := hKeep initZero (by decide) (by decide) (by decide) (by decide)
  have ho : bankNumbers ws fjOutputOrdinal=0 := hKeep fjOutputOrdinal (by decide) (by decide) (by decide) (by decide)
  have hHeader : fjPreparedDfaHeader ws 1 1 0 := ⟨hN,hM,hW,hPC,hz,ho⟩
  obtain ⟨⟨as,_,hA,hOutput⟩,_⟩ :=
    fj_header_writer_binary_exact delta 0 final j t ws hRows hLen hL (by rwa [hLen]) hHeader
  exact ⟨t,j,as,hA,hOutput⟩
