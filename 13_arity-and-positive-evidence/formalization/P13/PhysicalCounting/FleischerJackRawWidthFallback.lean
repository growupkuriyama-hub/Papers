import P13.PhysicalCounting.FleischerJackWriterSuccessRoute

/-! A noncanonical width can now trigger the fixed physical output
from an actually blank raw source tape. A correct length does not
bypass the exact width comparison. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (value)

def rawLengthWidthWriter {r : ℕ} (K : SourceWriter r 1) :=
  rawLengthWriter (sourceWidthOutput K)

theorem wrong_width_raw_source_writes_fallback {r : ℕ} (K : SourceWriter r 1)
    {raw : List Bool} {B : DfaSourceFields} (hp : parseSourceFields raw=some B)
    (hShape : B.table.payload.length=B.table.states*(B.table.alphabet*B.table.bits)+B.table.states)
    (hStates : 0<B.table.states) (hWrong : B.table.bits≠DiagnosticColumns.tableBitWidth B.table.states) :
    let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
    let x := listInput raw
    let M := compileWriter (rawLengthWidthWriter K)
    let start := unboundedStart M.machine
    (∃ as, Within M.machine x (2*cap+1) start as ∧
      read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits) ∧
    (∀ as, read (unboundedStep M.machine x) start as=none →
      emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits) := by
  let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
  let x := listInput raw
  let W := sourceWidthOutput K
  let M := compileWriter (rawLengthWidthWriter K)
  obtain ⟨bad,t,ws,as,p,j,hData,hLen,hL,hR,hOK,hFlag,hQ,hW,hM,hN,hStride,hPrefix,hFull,hJ,hKeep,hE,hB⟩ :=
    blank_source_length_decision_first hp
  have hGood : blankSourceLengthBad p=false := hFlag.trans (hOK.mpr hShape)
  have hZero : bankNumbers ws initZero=0 := hKeep initZero
    (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
    (by decide) (by decide) (by decide) (by decide)
  have hFit : Length.width (bankNumbers ws initN-1)<ws.length := by
    obtain ⟨hs,_,_,_⟩ := source_fields_le_raw_length hp
    rw [hN,hLen]
    have hSmall : B.table.states-1<2^Length.width raw.length :=
      ((Nat.sub_le _ _).trans hs).trans_lt (Length.fits_width _)
    have hLe := Length.width_min hSmall
    unfold diagnosticRegisterWidth
    omega
  obtain ⟨⟨bs,hB',hAcc,hOut⟩,_⟩ :=
    malformed_width_writes_fallback K x j diagnosticOrigin t ws hL hData (by rwa [hLen]) hZero
      (by rwa [hN]) hFit (by rwa [hW,hN])
  rw [hLen] at hB'
  obtain ⟨cs,hTrace,hRead,hWord⟩ := deterministic_binary_output_to_virtual W x
    (bankAt W.machine.initial j diagnosticOrigin t) bs malformedFallbackBits hB' hAcc hOut
  have hRoute := fallback_verdict_good_trace blankSourceLengthDecision blankSourceLengthExit
    blankSourceLengthBad W x hE hB hGood hTrace hRead hWord
  have hStart : encode (mapConfig leftPC (initial (n:=raw.length) blankSourceLengthDecision))=
      unboundedStart M.machine := encode_initial (rawLengthWidthWriter K).machine
  rw [hStart] at hRoute
  exact hRoute

def rawDomainSize (checkStart : Bool) : Fin 128 := if checkStart then initN else initM
def rawDomainCandidate (checkStart : Bool) : Fin 128 := if checkStart then initStartState else initZero

def rawLengthDomainWriter {r : ℕ} (checkStart : Bool) (K : SourceWriter r 1) :=
  rawLengthWriter (sourceRangeOutput (rawDomainSize checkStart) (rawDomainCandidate checkStart) widthScratch K)

theorem failed_raw_domain_writes_fallback {r : ℕ} (checkStart : Bool) (K : SourceWriter r 1)
    {raw : List Bool} {B : DfaSourceFields} (hp : parseSourceFields raw=some B)
    (hShape : B.table.payload.length=B.table.states*(B.table.alphabet*B.table.bits)+B.table.states)
    (hWrong : if checkStart then ¬B.start<B.table.states else B.table.alphabet=0) :
    let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
    let x := listInput raw
    let M := compileWriter (rawLengthDomainWriter checkStart K)
    let start := unboundedStart M.machine
    (∃ as, Within M.machine x (2*cap+1) start as ∧
      read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits) ∧
    (∀ as, read (unboundedStep M.machine x) start as=none →
      emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits) := by
  let x := listInput raw
  let s := rawDomainSize checkStart
  let c := rawDomainCandidate checkStart
  let W := sourceRangeOutput s c widthScratch K
  let M := compileWriter (rawLengthDomainWriter checkStart K)
  obtain ⟨bad,t,ws,as,p,j,hData,hLen,hL,hR,hOK,hFlag,hQ,hW,hM,hN,hStride,hPrefix,hFull,hJ,hKeep,hE,hB⟩ :=
    blank_source_length_decision_first hp
  have hGood : blankSourceLengthBad p=false := hFlag.trans (hOK.mpr hShape)
  have hZero : bankNumbers ws initZero=0 := hKeep initZero
    (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
    (by decide) (by decide) (by decide) (by decide)
  have hDistinct : s≠widthScratch := by cases checkStart <;> decide
  have hRange : ¬value (column c ws)<value (column s ws) := by
    change ¬bankNumbers ws (rawDomainCandidate checkStart)<bankNumbers ws (rawDomainSize checkStart)
    cases checkStart
    · simp only [Bool.false_eq_true,if_false] at hWrong
      simp [rawDomainCandidate,rawDomainSize,hZero,hM,hWrong]
    · simp only [if_true] at hWrong
      simpa [rawDomainCandidate,rawDomainSize,hQ,hN] using hWrong
  obtain ⟨⟨bs,hB',hAcc,hOut⟩,_⟩ :=
    malformed_range_writes_fallback s c widthScratch hDistinct K x j diagnosticOrigin t ws
      hL hData (by rwa [hLen]) hRange
  rw [hLen] at hB'
  obtain ⟨cs,hTrace,hRead,hWord⟩ := deterministic_binary_output_to_virtual W x
    (bankAt W.machine.initial j diagnosticOrigin t) bs malformedFallbackBits hB' hAcc hOut
  have hRoute := fallback_verdict_good_trace blankSourceLengthDecision blankSourceLengthExit
    blankSourceLengthBad W x hE hB hGood hTrace hRead hWord
  have hStart : encode (mapConfig leftPC (initial (n:=raw.length) blankSourceLengthDecision))=
      unboundedStart M.machine := encode_initial (rawLengthDomainWriter checkStart K).machine
  rw [hStart] at hRoute
  exact hRoute

end P13.Diagnostics.Indexed.PhysicalAdapter
