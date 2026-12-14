import P13.PhysicalCounting.FleischerJackRangeGoodRoute

/-! One fixed physical writer now handles canonical sources and
the actual length, start and alphabet errors in one serial route. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def domainRoutedDfaWriter := rawLengthWriter (checkedDomainWriter fjHeaderAcceptingWriter)

abbrev RawWriterWitness {k : ℕ} (W : SourceWriter k 1) (raw out : List Bool) : Prop :=
  let x := listInput raw
  let M := compileWriter W
  let start := unboundedStart M.machine
  (∃ as, Within M.machine x (preparedCap raw.length) start as ∧
     read (unboundedStep M.machine x) start as=none ∧
     emission (unboundedStep M.machine x) (M.outputAt x) start as=out) ∧
  (∀ as, read (unboundedStep M.machine x) start as=none →
     emission (unboundedStep M.machine x) (M.outputAt x) start as=out)

theorem wrong_length_on_domain_router {raw : List Bool} {B : DfaSourceFields}
    (h : parseSourceFields raw=some B)
    (hWrong : B.table.payload.length≠B.table.states*(B.table.alphabet*B.table.bits)+B.table.states) :
    RawWriterWitness domainRoutedDfaWriter raw malformedFallbackBits :=
  malformed_length_writes_fallback (checkedDomainWriter fjHeaderAcceptingWriter) h hWrong

set_option maxHeartbeats 1000000 in
theorem wrong_domain_on_domain_router {raw : List Bool} {B : DfaSourceFields}
    (h : parseSourceFields raw=some B)
    (hShape : B.table.payload.length=B.table.states*(B.table.alphabet*B.table.bits)+B.table.states)
    (hWrong : ¬(B.start<B.table.states ∧ 0<B.table.alphabet)) :
    RawWriterWitness domainRoutedDfaWriter raw malformedFallbackBits := by
  let x := listInput raw
  let U := fjHeaderAcceptingWriter
  let W := checkedDomainWriter U
  let M := compileWriter domainRoutedDfaWriter
  obtain ⟨bad,t,ws,as,p,j,hData,hLen,hL,hR,hOK,hFlag,hQ,hW,hM,hN,hStride,hPrefix,hFull,hJ,hKeep,hE,hB⟩ :=
    blank_source_length_decision_first h
  have hGood : blankSourceLengthBad p=false := hFlag.trans (hOK.mpr hShape)
  have hZero : bankNumbers ws initZero=0 := hKeep initZero
    (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
    (by decide) (by decide) (by decide) (by decide)
  have hNo : ¬(bankNumbers ws initStartState<bankNumbers ws initN ∧ 0<bankNumbers ws initM) := by
    rwa [hQ,hN,hM]
  obtain ⟨⟨bs,hB',hA,hOut⟩,_⟩ :=
    checked_domain_writer_output U x j diagnosticOrigin t ws hL hData (by rwa [hLen])
      hZero malformedFallbackBits (fun h1 h2 => (hNo ⟨h1,h2⟩).elim)
  rw [hLen] at hB'
  have he : (if bankNumbers ws initStartState<bankNumbers ws initN ∧ 0<bankNumbers ws initM
    then malformedFallbackBits else malformedFallbackBits)=malformedFallbackBits := by simp
  rw [he] at hOut
  obtain ⟨cs,hTrace,hRead,hWord⟩ := deterministic_binary_output_to_virtual W x
    (bankAt W.machine.initial j diagnosticOrigin t) bs malformedFallbackBits hB' hA hOut
  have hRoute := fallback_verdict_good_trace blankSourceLengthDecision blankSourceLengthExit
    blankSourceLengthBad W x hE hB hGood hTrace hRead hWord
  have hStart : encode (mapConfig leftPC (initial (n:=raw.length) blankSourceLengthDecision))=
      unboundedStart M.machine := encode_initial domainRoutedDfaWriter.machine
  rw [hStart] at hRoute
  exact hRoute

set_option maxHeartbeats 1000000 in
theorem canonical_on_domain_router {n m : ℕ} (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (final : Fin n→Bool) (hm : 0<m) :
    let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)
    RawWriterWitness domainRoutedDfaWriter (encodeDfaSource d q₀ final) (encodeTableFooter F) := by
  let raw := encodeDfaSource d q₀ final
  let x := listInput raw
  let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
  let U := fjHeaderAcceptingWriter
  let W := checkedDomainWriter U
  let M := compileWriter domainRoutedDfaWriter
  let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)
  let out := encodeTableFooter F
  let B : DfaSourceFields := ⟨dfaSourceFooter d q₀ final,q₀.val⟩
  have hp : parseSourceFields raw=some B := (parse_source_iff raw B).mpr (encode_source_fields_dfa d q₀ final)
  have hv : ValidSourceFields B := valid_raw_dfa_source hm d q₀ final
  obtain ⟨bad,t,ws,as,p,j,hData,hLen,hL,hR,hOK,hFlag,hQ,hW,hM,hN,hStride,hPrefix,hFull,hJ,hKeep,hE,hB⟩ :=
    blank_source_length_decision_first hp
  have hGood : blankSourceLengthBad p=false := hFlag.trans (hOK.mpr hv.2.2.2.1)
  have hZero : bankNumbers ws initZero=0 := hKeep initZero
    (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
    (by decide) (by decide) (by decide) (by decide)
  have hOrdinal : bankNumbers ws fjOutputOrdinal=0 := hKeep fjOutputOrdinal
    (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
    (by decide) (by decide) (by decide) (by decide)
  have hYes : bankNumbers ws initStartState<bankNumbers ws initN ∧ 0<bankNumbers ws initM := by
    rw [hQ,hN,hM]
    exact ⟨q₀.isLt,hm⟩
  obtain ⟨⟨bs,hTrace,hA,hOut⟩,_⟩ :=
    checked_domain_writer_output U x j diagnosticOrigin t ws hL hData (by rwa [hLen]) hZero out (by
      intro _ _ u zs hData' hLen' hL' hR' hFrame
      have keep (k : Fin 128) (hk : k≠widthScratch) : bankNumbers zs k=bankNumbers ws k :=
        congrArg value (hFrame k hk)
      have hHeader : fjPreparedDfaHeader zs n m q₀.val :=
        ⟨(keep _ (by decide)).trans hN,(keep _ (by decide)).trans hM,(keep _ (by decide)).trans hW,
          (keep _ (by decide)).trans hQ,(keep _ (by decide)).trans hZero,(keep _ (by decide)).trans hOrdinal⟩
      obtain ⟨v,pc,debit,hCall⟩ :=
        fj_header_emitter_first d q₀ final j u zs hData' (hLen'.trans hLen) hL'
          (by rwa [hLen']) hHeader
      obtain ⟨cs,hB',hRead,hWord⟩ := writer_call_accept_virtual hCall
      rw [hLen]
      exact ⟨cs,hB',hRead,hWord⟩)
  rw [hLen] at hTrace
  rw [if_pos hYes] at hOut
  obtain ⟨ds,hTrace',hRead,hWord⟩ := deterministic_binary_output_to_virtual W x
    (bankAt W.machine.initial j diagnosticOrigin t) bs out hTrace hA hOut
  have hRoute := fallback_verdict_good_trace blankSourceLengthDecision blankSourceLengthExit
    blankSourceLengthBad W x hE hB hGood hTrace' hRead hWord
  have hStart : encode (mapConfig leftPC (initial (n:=raw.length) blankSourceLengthDecision))=
      unboundedStart M.machine := encode_initial domainRoutedDfaWriter.machine
  rw [hStart] at hRoute
  exact hRoute

end P13.Diagnostics.Indexed.PhysicalAdapter
