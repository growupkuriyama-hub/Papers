import P13.PhysicalCounting.FleischerJackParsedSerialWriter
import P13.PhysicalCounting.FleischerJackDelimiterScan

/-! Total standard binary write-only reduction on raw source strings.
A finite delimiter count forwards a valid syntax to the one serial
numeric/output program, or writes a fixed negative instance. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (rewindInput rewindExit rewindConfig)
open DiagnosticColumns

def syntaxGoodDfaWriter :=
  linkWriter (silentSourceWriter rewindInput) parsedSerialDfaWriter rewindExit
    (fun _ => parsedSerialDfaWriter.machine.initial)

def totalizedDfaWriter :=
  fallbackVerdictWriter sourceDelimiterScan sourceDelimiterStop sourceDelimiterBad syntaxGoodDfaWriter

def totalizedStandardDfaWriter := compileWriter totalizedDfaWriter

abbrev totalizedDfaControls := controlSize (virtualControls totalizedDfaWriter.machine)

def RawEmptyDfa (raw : List Bool) : Prop :=
  ∃ (n m : ℕ) (_ : 0<m) (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool),
    raw=encodeDfaSource d q₀ final ∧ ¬FleischerJack.accepted d q₀ final

theorem syntax_good_writer_rewind (raw out : List Bool) (hW : RawWriterWitness parsedSerialDfaWriter raw out) :
    let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
    let x := listInput raw
    let j : Fin (raw.length+2) := ⟨raw.length+1,by omega⟩
    let start := bankAt syntaxGoodDfaWriter.machine.initial j 0 (fun _ => blank)
    ∃ as, BoundedTrace syntaxGoodDfaWriter.machine x cap start as ∧
      read (TwoTrack.step syntaxGoodDfaWriter.machine x) start as=none ∧
      emission (TwoTrack.step syntaxGoodDfaWriter.machine x) (syntaxGoodDfaWriter.outputAt x) start as=out := by
  let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
  let x := listInput raw
  let j : Fin (raw.length+2) := ⟨raw.length+1,by omega⟩
  let t : ℕ→Symbol := fun _ => blank
  obtain ⟨⟨as,hB,hA,hO⟩,_⟩ := hW
  have hStart : unboundedStart (compileWriter parsedSerialDfaWriter).machine =
      encode (initial (n:=raw.length) parsedSerialDfaWriter.machine) := (encode_initial parsedSerialDfaWriter.machine).symm
  rw [hStart] at hB hA hO
  have hCap : preparedCap raw.length=2*cap+1 := rfl
  rw [hCap] at hB
  obtain ⟨bs,hB',hA',hO'⟩ := deterministic_binary_output_to_virtual parsedSerialDfaWriter x
    (initial parsedSerialDfaWriter.machine) as out hB hA hO
  have hRewind := Counter.rewind_first_exit x j 0 t
  have hRewindB := rewind_bound x (rewindConfig 0 j 0 t)
    (Nat.zero_le cap) (List.replicate (j.val+1) 0)
  exact silent_writer_chain_virtual rewindInput parsedSerialDfaWriter rewindExit x hRewind hRewindB
    out hB' hA' hO'

set_option maxHeartbeats 1000000 in
theorem totalized_when_missing (raw : List Bool) (hp : parseSourceFields raw=none) :
    RawWriterWitness totalizedDfaWriter raw malformedFallbackBits := by
  let N := raw.length
  let cap := 128+128*diagnosticRegisterWidth (Length.width N)
  let x := listInput raw
  let t : ℕ→Symbol := fun _ => blank
  let M := totalizedStandardDfaWriter
  let q := sourceDelimiterResult (decide (4≤raw.count false))
  obtain ⟨hSyntax,hE,hB⟩ := source_delimiter_scan_first raw 0 t
  have hBad : sourceDelimiterBad q=true := by
    cases he : sourceDelimiterBad q
    · have hSome := hSyntax.mp he
      simp [hp] at hSome
    · rfl
  have hRoute := fallback_verdict_bad_trace sourceDelimiterScan sourceDelimiterStop sourceDelimiterBad
    syntaxGoodDfaWriter x hE (hB.mono (Nat.zero_le cap)) (Nat.zero_le cap) hBad
  have hStart : encode (mapConfig leftPC (bankAt sourceDelimiterScan.initial (0 : Fin (N+2)) 0 t))=
      unboundedStart M.machine := encode_initial totalizedDfaWriter.machine
  rw [hStart] at hRoute
  exact hRoute

set_option maxHeartbeats 1000000 in
theorem totalized_when_parsed {raw : List Bool} {B : DfaSourceFields} (hp : parseSourceFields raw=some B)
    (out : List Bool) (hW : RawWriterWitness parsedSerialDfaWriter raw out) :
    RawWriterWitness totalizedDfaWriter raw out := by
  let N := raw.length
  let cap := 128+128*diagnosticRegisterWidth (Length.width N)
  let x := listInput raw
  let t : ℕ→Symbol := fun _ => blank
  let M := totalizedStandardDfaWriter
  let q := sourceDelimiterResult (decide (4≤raw.count false))
  obtain ⟨hSyntax,hE,hB⟩ := source_delimiter_scan_first raw 0 t
  have hGood : sourceDelimiterBad q=false := hSyntax.mpr (by simp [hp])
  obtain ⟨bs,hTrace,hRead,hWord⟩ := syntax_good_writer_rewind raw out hW
  have hRoute := fallback_verdict_good_trace sourceDelimiterScan sourceDelimiterStop sourceDelimiterBad
    syntaxGoodDfaWriter x hE (hB.mono (Nat.zero_le cap)) hGood hTrace hRead hWord
  have hStart : encode (mapConfig leftPC (bankAt sourceDelimiterScan.initial (0 : Fin (N+2)) 0 t))=
      unboundedStart M.machine := encode_initial totalizedDfaWriter.machine
  rw [hStart] at hRoute
  exact hRoute

theorem totalized_when_invalid (raw : List Bool) (h : validateSourceFields raw=none) :
    RawWriterWitness totalizedDfaWriter raw malformedFallbackBits := by
  cases hp : parseSourceFields raw with
  | none => exact totalized_when_missing raw hp
  | some B =>
    have hV : ¬ValidSourceFields B := by
      intro hv
      have he : validateSourceFields raw=some B :=
        (validate_source_iff raw B).mpr ⟨(parse_source_iff raw B).mp hp,hv⟩
      rw [h] at he
      cases he
    exact totalized_when_parsed hp _ (invalid_numeric_on_parsed_serial_writer hp hV)

theorem totalized_when_canonical {n m : ℕ} (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (final : Fin n→Bool) (hm : 0<m) :
    let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)
    RawWriterWitness totalizedDfaWriter (encodeDfaSource d q₀ final) (encodeTableFooter F) :=
  totalized_when_parsed ((parse_source_iff _ _).mpr (encode_source_fields_dfa d q₀ final)) _
    (canonical_on_parsed_serial_writer d q₀ final hm)

theorem totalized_dfa_writer_exact (raw : List Bool) :
    ∃ out, RawWriterWitness totalizedDfaWriter raw out ∧
      (Reach (unboundedStep standardDiagnosticMachine (listInput out))
        (unboundedStart standardDiagnosticMachine) none ↔ RawEmptyDfa raw) := by
  cases hp : parseSourceFields raw with
  | none =>
    refine ⟨malformedFallbackBits,totalized_when_missing raw hp,
      ⟨fun ha => (malformed_fallback_target_rejects ha).elim,?_⟩⟩
    rintro ⟨n,m,hm,d,q₀,final,hEq,_⟩
    rw [hEq,←encode_source_fields_dfa d q₀ final,parse_encode_source] at hp
    cases hp
  | some F =>
    obtain ⟨out,hW,hTarget⟩ := parsed_serial_writer_output hp
    exact ⟨out,totalized_when_parsed hp _ hW,hTarget⟩

/-- The actual fixed reduction has a polynomial successful output
witness and logarithmic space on every branch, even on malformed
raw strings. Its literal output has exactly the required polarity. -/
theorem totalized_dfa_reduction_all_raw (raw : List Bool) :
    let N := raw.length
    let x := listInput raw
    let M := totalizedStandardDfaWriter
    let cap := preparedCap N
    let start := unboundedStart M.machine
    (∀ as, Within M.machine x cap start as) ∧ cap+1≤2304*inputBits N+5890 ∧
      ∃ as out, as.length+1≤configurationCoefficient 2304 5890 totalizedDfaControls*(N+1)^(1+1+2304) ∧
        read (unboundedStep M.machine x) start as=none ∧
        emission (unboundedStep M.machine x) (M.outputAt x) start as=out ∧
        (Reach (unboundedStep standardDiagnosticMachine (listInput out))
          (unboundedStart standardDiagnosticMachine) none ↔ RawEmptyDfa raw) := by
  let M := totalizedStandardDfaWriter
  let x := listInput raw
  obtain ⟨out,⟨⟨as,hB,hA,hOut⟩,_⟩,hTarget⟩ := totalized_dfa_writer_exact raw
  obtain ⟨bs,hLen,_,hRead,hWord⟩ := deterministic_short_output M x hB hA hOut
  exact ⟨fun cs => deterministic_within_all M.machine x hB hA cs,fj_standard_emitter_space _,
    bs,out,hLen.trans (physical_prepared_polynomial_card _ _),hRead,hWord,hTarget⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
