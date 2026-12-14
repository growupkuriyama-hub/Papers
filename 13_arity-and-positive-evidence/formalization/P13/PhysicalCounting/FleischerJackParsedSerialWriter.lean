import P13.PhysicalCounting.FleischerJackCellWriterGeneric

/-! One serial write-only physical source machine covers every raw
input whose four-field syntax parses. All numeric errors select the
same negative target. A canonical source selects its literal target. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open DiagnosticColumns

def parsedSerialDfaWriter := rawWidthRouter (checkedCellWriter fjHeaderAcceptingWriter)

set_option maxHeartbeats 1400000 in
theorem canonical_on_parsed_serial_writer {n m : ℕ} (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (final : Fin n→Bool) (hm : 0<m) :
    let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)
    RawWriterWitness parsedSerialDfaWriter (encodeDfaSource d q₀ final) (encodeTableFooter F) := by
  let raw := encodeDfaSource d q₀ final
  let U := fjHeaderAcceptingWriter
  let K := checkedCellWriter U
  let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)
  let out := encodeTableFooter F
  let B : DfaSourceFields := ⟨dfaSourceFooter d q₀ final,q₀.val⟩
  have hp : parseSourceFields raw=some B := (parse_source_iff raw B).mpr (encode_source_fields_dfa d q₀ final)
  have hv : ValidSourceFields B := valid_raw_dfa_source hm d q₀ final
  have hs : parsedShapeOK B := hv.2.2.2.1
  have hd : parsedDomainOK B := ⟨hv.2.1,hv.1⟩
  have hw : parsedWidthOK B := hv.2.2.1
  have hc : FooterCellsInRange B.table := hv.2.2.2.2
  have hW := raw_width_writer_on_parse K hp out (by
    intro hS hD hWidth t ws j hPrep
    have hCall := raw_cell_writer_on_bank U hp hS hD hWidth j t ws hPrep out (by
      intro _ u zs i hReady
      obtain ⟨hRows,hLen,hL,hR,hQ,hN,hM,hW,hZero,hOrdinal⟩ := hReady
      have hHeader : fjPreparedDfaHeader zs n m q₀.val := ⟨hN,hM,hW,hQ,hZero,hOrdinal⟩
      obtain ⟨v,pc,debit,hWriter⟩ := fj_header_emitter_first d q₀ final i u zs hRows hLen hL hR hHeader
      exact writer_call_accept_virtual hWriter)
    simpa only [hc,if_pos] using hCall)
  rw [if_pos (show parsedShapeOK B ∧ parsedDomainOK B ∧ parsedWidthOK B from ⟨hs,hd,hw⟩)] at hW
  exact hW

set_option maxHeartbeats 1000000 in
theorem invalid_numeric_on_parsed_serial_writer {raw : List Bool} {B : DfaSourceFields}
    (hp : parseSourceFields raw=some B) (hv : ¬ValidSourceFields B) :
    RawWriterWitness parsedSerialDfaWriter raw malformedFallbackBits := by
  let U := fjHeaderAcceptingWriter
  let K := checkedCellWriter U
  have hW := raw_width_writer_on_parse K hp malformedFallbackBits (by
    intro hs hd hw t ws j hPrep
    have hn : ¬FooterCellsInRange B.table := fun hc => hv ⟨hd.2,hd.1,hw,hs,hc⟩
    have hCall := raw_cell_writer_on_bank U hp hs hd hw j t ws hPrep malformedFallbackBits
      (fun hc => (hn hc).elim)
    simpa only [hn,if_neg] using hCall)
  have he : (if parsedShapeOK B ∧ parsedDomainOK B ∧ parsedWidthOK B then
    malformedFallbackBits else malformedFallbackBits)=malformedFallbackBits := by split <;> rfl
  rw [he] at hW
  exact hW

/-- Every delimited raw source gets a unique, bounded physical output
of the same binary writer. On malformed numeric data there is no
promise about unused bytes. Raw strings without four separators
are not yet connected to this write-only controller. -/
theorem parsed_serial_writer_output {raw : List Bool} {B : DfaSourceFields}
    (hp : parseSourceFields raw=some B) :
    ∃ out, RawWriterWitness parsedSerialDfaWriter raw out ∧
      (Reach (unboundedStep standardDiagnosticMachine (listInput out))
        (unboundedStart standardDiagnosticMachine) none ↔
        ∃ (n m : ℕ) (_ : 0<m) (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool),
          raw=encodeDfaSource d q₀ final ∧ ¬FleischerJack.accepted d q₀ final) := by
  let M := compileWriter parsedSerialDfaWriter
  by_cases hv : ValidSourceFields B
  · obtain ⟨d,q₀,final,hs⟩ := source_validator_decodes_dfa B hv
    have hRaw : raw=encodeDfaSource d q₀ final := ((parse_source_iff raw B).mp hp).symm.trans hs
    have hm : 0<B.table.alphabet := hv.1
    let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates B.table.states)
      (FleischerJack.table d q₀ final)
    let out := encodeTableFooter F
    have hOutput : RawWriterWitness parsedSerialDfaWriter raw out := by
      rw [hRaw]
      exact canonical_on_parsed_serial_writer d q₀ final hm
    refine ⟨out,hOutput,?_⟩
    constructor
    · intro h
      exact ⟨_,_,hm,d,q₀,final,hRaw,(standard_diagnostic_fj_nonempty_alphabet d q₀ final hm).mp h⟩
    · rintro ⟨n',m',hm',d',q',f',hRaw',hEmpty⟩
      let F' := tableFooterOf (by unfold fjStates; omega : 0<fjStates n') (FleischerJack.table d' q' f')
      have hOut' : RawWriterWitness parsedSerialDfaWriter raw (encodeTableFooter F') := by
        rw [hRaw']
        exact canonical_on_parsed_serial_writer d' q' f' hm'
      obtain ⟨⟨as,_,ha,hw⟩,_⟩ := hOutput
      obtain ⟨⟨bs,_,hb,hw'⟩,_⟩ := hOut'
      have he : out=encodeTableFooter F' :=
        hw.symm.trans ((deterministic_success_output_unique M (listInput raw) _ as bs ha hb).trans hw')
      rw [he]
      exact (standard_diagnostic_fj_nonempty_alphabet d' q' f' hm').mpr hEmpty
  · refine ⟨malformedFallbackBits,invalid_numeric_on_parsed_serial_writer hp hv,?_⟩
    constructor
    · intro h
      exact (malformed_fallback_target_rejects h).elim
    · rintro ⟨n,m,hm,d,q₀,final,hRaw,_⟩
      rw [hRaw,←encode_source_fields_dfa d q₀ final,parse_encode_source] at hp
      have he : (⟨dfaSourceFooter d q₀ final,q₀.val⟩ : DfaSourceFields)=B := Option.some.inj hp
      exact (hv (he ▸ valid_raw_dfa_source hm d q₀ final)).elim

end P13.Diagnostics.Indexed.PhysicalAdapter
