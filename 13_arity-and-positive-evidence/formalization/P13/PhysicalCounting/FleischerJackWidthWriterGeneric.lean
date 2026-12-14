import P13.PhysicalCounting.FleischerJackRawDomainWriterGeneric

/-! Compose the exact width verdict as a physical writer stage, with
both arms verified against the same prepared bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)
open DiagnosticColumns

set_option maxHeartbeats 900000 in
theorem source_width_writer_on_bank {r N : ℕ} (K : SourceWriter r 1)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hl : t b=marker) (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hz : bankNumbers ws initZero=0) (hn : 0<bankNumbers ws initN)
    (hFit : Length.width (bankNumbers ws initN-1)<ws.length) (out : List Bool)
    (hK : bankNumbers ws initW=tableBitWidth (bankNumbers ws initN) →
      ∀ t' ws', Rows t' (b+1) ws' → ws'.length=ws.length →
        t' b=marker → t' (b+1+128*ws.length)=marker →
        (∀ k,¬SourceWidthTemp k → bankNumbers ws' k=bankNumbers ws k) →
        let cap := b+1+128*ws.length
        let p := bankAt K.machine.initial i b t'
        ∃ bs, BoundedTrace K.machine x cap p bs ∧ read (TwoTrack.step K.machine x) p bs=none ∧
          emission (TwoTrack.step K.machine x) (K.outputAt x) p bs=out) :
    let cap := b+1+128*ws.length
    let U := sourceWidthOutput K
    let M := compileWriter U
    let start := encode (bankAt U.machine.initial i b t)
    let wanted := if bankNumbers ws initW=tableBitWidth (bankNumbers ws initN) then out else malformedFallbackBits
    (∃ as, Within M.machine x (2*cap+1) start as ∧ read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=wanted) ∧
    (∀ as, read (unboundedStep M.machine x) start as=none →
      emission (unboundedStep M.machine x) (M.outputAt x) start as=wanted) := by
  by_cases hWidth : bankNumbers ws initW=tableBitWidth (bankNumbers ws initN)
  · simp only [hWidth,if_true]
    let A := sourceCanonicalWidth
    let D := alignedCompare initW widthLo
    let f : Fin A.controls→Fin (virtualControls D) := fun _ => D.initial
    obtain ⟨u,zs,as,p,hData,hLen,hL,hR,hVal,hFrame,hE,hB⟩ :=
      source_canonical_width_first x i b t ws hl hRows hr hz hn hFit
    obtain ⟨bad,v,bs,q,hData',hL',hR',hEq,hFlag,hExit,hTrace⟩ :=
      aligned_compare_first initW widthLo x i b u zs hL hData (by rwa [hLen])
    change (bad=false ↔ bankNumbers zs initW=bankNumbers zs widthLo) at hEq
    rw [hVal,hFrame initW (by unfold SourceWidthTemp; decide)] at hEq
    have hGood : bad=false := hEq.mpr hWidth
    have hEntry : resumeConfig f (bankAt p i b u)=bankAt D.initial i b u := rfl
    rw [hLen] at hTrace hR'
    have hAll := linked_first_exit A.source D A.exit alignedCompareExit f x (0 : Fin 1)
      hE (hEntry.symm ▸ hExit)
    obtain ⟨hAllB,_⟩ := hE.chain_bounded A.source D A.exit f x (0 : Fin 1) hB (hEntry.symm ▸ hTrace)
    have hTag : sourceWidthDecisionBad (rightPC q)=false := by
      simpa [sourceWidthDecisionBad,rightPC] using hFlag.trans hGood
    obtain ⟨cs,hTrace',hRead,hWord⟩ := hK hWidth v zs hData' hLen hL' hR' hFrame
    exact fallback_verdict_good_trace sourceWidthDecision.source sourceWidthDecision.exit sourceWidthDecisionBad
      K x hAll hAllB hTag hTrace' hRead hWord
  · simp only [hWidth,if_false]
    exact malformed_width_writes_fallback K x i b t ws hl hRows hr hz hn hFit hWidth

abbrev parsedWidthOK (B : DfaSourceFields) : Prop := B.table.bits=tableBitWidth B.table.states

def rawWidthRouter {r : ℕ} (K : SourceWriter r 1) := rawDomainWriter (sourceWidthOutput K)

set_option maxHeartbeats 1000000 in
theorem raw_width_writer_on_parse {r : ℕ} (K : SourceWriter r 1)
    {raw : List Bool} {B : DfaSourceFields} (hp : parseSourceFields raw=some B) (out : List Bool)
    (hK : parsedShapeOK B → parsedDomainOK B → parsedWidthOK B →
      ∀ t ws (j : Fin (raw.length+2)), RawContinuationShape raw B t ws →
      let x := listInput raw
      let p := bankAt K.machine.initial j diagnosticOrigin t
      let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
      ∃ bs, BoundedTrace K.machine x cap p bs ∧ read (TwoTrack.step K.machine x) p bs=none ∧
        emission (TwoTrack.step K.machine x) (K.outputAt x) p bs=out) :
    RawWriterWitness (rawWidthRouter K) raw
      (if parsedShapeOK B ∧ parsedDomainOK B ∧ parsedWidthOK B then out else malformedFallbackBits) := by
  let widthOut := if parsedWidthOK B then out else malformedFallbackBits
  let W := sourceWidthOutput K
  let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
  let x := listInput raw
  have hComp := raw_domain_writer_on_parse W hp widthOut (by
    intro hShape hDom t ws j hPrep
    obtain ⟨hRows,hLen,hL,hR,hQ,hN,hM,hW,hZ,hOrdinal⟩ := hPrep
    have hn : 0<bankNumbers ws initN := hN.symm ▸ Nat.zero_lt_of_lt hDom.1
    obtain ⟨hs,_,_,_⟩ := source_fields_le_raw_length hp
    have hFit : Length.width (bankNumbers ws initN-1)<ws.length := by
      rw [hN,hLen]
      have hSmall : B.table.states-1<2^Length.width raw.length :=
        ((Nat.sub_le _ _).trans hs).trans_lt (Length.fits_width _)
      have hLe := Length.width_min hSmall
      unfold diagnosticRegisterWidth
      omega
    obtain ⟨⟨as,hB,hA,hWord⟩,_⟩ :=
      source_width_writer_on_bank K x j diagnosticOrigin t ws hL hRows hR hZ hn hFit out (by
        intro hWidth u zs hData hLen' hL' hR' hFrame
        have hWidth' : parsedWidthOK B := by unfold parsedWidthOK; rwa [←hW,←hN]
        have hPrep' : RawContinuationShape raw B u zs :=
          ⟨hData,hLen'.trans hLen,hL',by rwa [hLen'],
          (hFrame _ (by unfold SourceWidthTemp; decide)).trans hQ,
          (hFrame _ (by unfold SourceWidthTemp; decide)).trans hN,
          (hFrame _ (by unfold SourceWidthTemp; decide)).trans hM,
          (hFrame _ (by unfold SourceWidthTemp; decide)).trans hW,
          (hFrame _ (by unfold SourceWidthTemp; decide)).trans hZ,
          (hFrame _ (by unfold SourceWidthTemp; decide)).trans hOrdinal⟩
        rw [hLen]
        exact hK hShape hDom hWidth' u zs j hPrep')
    rw [hLen] at hB
    rw [hW,hN] at hWord
    exact deterministic_binary_output_to_virtual W x (bankAt W.machine.initial j diagnosticOrigin t)
      as widthOut hB hA hWord)
  have he : (if parsedShapeOK B ∧ parsedDomainOK B then widthOut else malformedFallbackBits)=
      (if parsedShapeOK B ∧ parsedDomainOK B ∧ parsedWidthOK B then out else malformedFallbackBits) := by
    by_cases hBoth : parsedShapeOK B ∧ parsedDomainOK B
    · rw [if_pos hBoth]
      by_cases hw : parsedWidthOK B
      · rw [show widthOut=out from if_pos hw,if_pos ⟨hBoth.1,hBoth.2,hw⟩]
      · rw [show widthOut=malformedFallbackBits from if_neg hw,
          if_neg (show ¬(parsedShapeOK B ∧ parsedDomainOK B ∧ parsedWidthOK B) from fun h => hw h.2.2)]
    · rw [if_neg hBoth,
        if_neg (show ¬(parsedShapeOK B ∧ parsedDomainOK B ∧ parsedWidthOK B) from fun h => hBoth ⟨h.1,h.2.1⟩)]
  rw [he] at hComp
  exact hComp

end P13.Diagnostics.Indexed.PhysicalAdapter
