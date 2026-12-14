import P13.PhysicalCounting.FleischerJackRawDomainRouter

/-! A generic serial blank input writer for three checked source
requirements. The caller supplies the next stage only when all
three have passed, on the preserved live bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)

abbrev parsedShapeOK (B : DfaSourceFields) : Prop :=
  B.table.payload.length=B.table.states*(B.table.alphabet*B.table.bits)+B.table.states

abbrev parsedDomainOK (B : DfaSourceFields) : Prop := B.start<B.table.states ∧ 0<B.table.alphabet

def rawDomainWriter {r : ℕ} (K : SourceWriter r 1) := rawLengthWriter (checkedDomainWriter K)

abbrev RawContinuationShape (raw : List Bool) (B : DfaSourceFields) :=
  fun (t : ℕ→Symbol) (ws : List (Row 128)) =>
    Rows t 128 ws ∧ ws.length=diagnosticRegisterWidth (Length.width raw.length) ∧
    t diagnosticOrigin=marker ∧ t (diagnosticOrigin+1+128*ws.length)=marker ∧
    bankNumbers ws initStartState=B.start ∧ bankNumbers ws initN=B.table.states ∧
    bankNumbers ws initM=B.table.alphabet ∧ bankNumbers ws initW=B.table.bits ∧
    bankNumbers ws initZero=0 ∧ bankNumbers ws fjOutputOrdinal=0

set_option maxHeartbeats 1400000 in
theorem raw_domain_writer_on_parse {r : ℕ} (K : SourceWriter r 1)
    {raw : List Bool} {B : DfaSourceFields} (hp : parseSourceFields raw=some B) (out : List Bool)
    (hK : parsedShapeOK B → parsedDomainOK B →
      ∀ t ws (j : Fin (raw.length+2)), RawContinuationShape raw B t ws →
      let x := listInput raw
      let p := bankAt K.machine.initial j diagnosticOrigin t
      let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
      ∃ bs, BoundedTrace K.machine x cap p bs ∧ read (TwoTrack.step K.machine x) p bs=none ∧
        emission (TwoTrack.step K.machine x) (K.outputAt x) p bs=out) :
    RawWriterWitness (rawDomainWriter K) raw
      (if parsedShapeOK B ∧ parsedDomainOK B then out else malformedFallbackBits) := by
  let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
  let x := listInput raw
  let W := checkedDomainWriter K
  let M := compileWriter (rawDomainWriter K)
  by_cases hs : parsedShapeOK B
  · obtain ⟨bad,t,ws,as,p,j,hData,hLen,hL,hR,hOK,hFlag,hQ,hW,hM,hN,hStride,hPrefix,hFull,hJ,hKeep,hE,hB⟩ :=
      blank_source_length_decision_first hp
    have hGood : blankSourceLengthBad p=false := hFlag.trans (hOK.mpr hs)
    have hZero : bankNumbers ws initZero=0 := hKeep initZero
      (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
      (by decide) (by decide) (by decide) (by decide)
    have hOrdinal : bankNumbers ws fjOutputOrdinal=0 := hKeep fjOutputOrdinal
      (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
      (by decide) (by decide) (by decide) (by decide)
    obtain ⟨⟨bs,hB',hAccept,hWord⟩,_⟩ :=
      checked_domain_writer_output K x j diagnosticOrigin t ws hL hData (by rwa [hLen]) hZero out (by
        intro hn hm u zs hRows' hLen' hL' hR' hFrame
        have keep (k : Fin 128) (hk : k≠widthScratch) : bankNumbers zs k=bankNumbers ws k :=
          congrArg value (hFrame k hk)
        have hd : parsedDomainOK B := ⟨by rwa [hQ,hN] at hn,by rwa [hM] at hm⟩
        have hPrep : RawContinuationShape raw B u zs :=
          ⟨hRows',hLen'.trans hLen,hL',by rwa [hLen'],(keep _ (by decide)).trans hQ,
            (keep _ (by decide)).trans hN,(keep _ (by decide)).trans hM,(keep _ (by decide)).trans hW,
            (keep _ (by decide)).trans hZero,(keep _ (by decide)).trans hOrdinal⟩
        rw [hLen]
        exact hK hs hd u zs j hPrep)
    rw [hLen] at hB'
    let wanted := if parsedShapeOK B ∧ parsedDomainOK B then out else malformedFallbackBits
    have he : (if bankNumbers ws initStartState<bankNumbers ws initN ∧ 0<bankNumbers ws initM
      then out else malformedFallbackBits)=wanted := by
      rw [hQ,hN,hM]
      by_cases hd : parsedDomainOK B
      · rw [if_pos hd]
        exact (if_pos (And.intro hs hd)).symm
      · rw [if_neg hd]
        exact (if_neg (show ¬(parsedShapeOK B ∧ parsedDomainOK B) from fun hh => hd hh.2)).symm
    rw [he] at hWord
    obtain ⟨cs,hTrace,hRead,hOutput⟩ := deterministic_binary_output_to_virtual W x
      (bankAt W.machine.initial j diagnosticOrigin t) bs wanted hB' hAccept hWord
    have hRoute := fallback_verdict_good_trace blankSourceLengthDecision blankSourceLengthExit
      blankSourceLengthBad W x hE hB hGood hTrace hRead hOutput
    have hStart : encode (mapConfig leftPC (initial (n:=raw.length) blankSourceLengthDecision))=
        unboundedStart M.machine := encode_initial (rawDomainWriter K).machine
    rw [hStart] at hRoute
    exact hRoute
  · simp only [hs,false_and,dif_neg,if_false]
    exact malformed_length_writes_fallback W hp hs

end P13.Diagnostics.Indexed.PhysicalAdapter
