import P13.PhysicalCounting.FleischerJackSourceNumericValidator
import P13.PhysicalCounting.FleischerJackBlankShapeDecision

/-! The actual arbitrary-continuation validator on a syntactically
parsed raw source. No promises about its numeric fields or cells. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.CommandLoop
open TwoTrack.Counter (marker value)

def rawSourceValidatorThen {r : ℕ} (K : Source r 2) :=
  let T := sourceNumericThen K
  link (singleChoice blankSourceLengthDecision 2) (pad (Nat.le_succ _) T)
    blankSourceLengthExit (guardPC (fun p => !blankSourceLengthBad p) (fun _ => T.initial))

def RawSourcePreparedAccepts {q : ℕ} (M : Source q 2) (raw : List Bool) : Prop :=
  let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
  let x := listInput raw
  ∃ as, BoundedTrace M x cap (initial M) as ∧ read (TwoTrack.step M x) (initial M) as=none

set_option maxHeartbeats 1000000 in
theorem raw_source_validator_on_parse {r : ℕ} (K : Source r 2)
    {raw : List Bool} {B : DfaSourceFields} (h : parseSourceFields raw=some B) :
    let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
    let x := listInput raw
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (j : Fin (raw.length+2)),
      Rows u 128 zs ∧ zs.length=diagnosticRegisterWidth (Length.width raw.length) ∧
      u diagnosticOrigin=marker ∧ u cap=marker ∧
      bankNumbers zs initStartState=B.start ∧ bankNumbers zs initW=B.table.bits ∧
      bankNumbers zs initM=B.table.alphabet ∧ bankNumbers zs initN=B.table.states ∧
      (∀ k,¬SourceShapeTemp k → ¬SourceLengthTemp k → ¬SourceNumericTemp k →
        k≠initStartState → k≠initW → k≠initM → k≠initN →
        bankNumbers zs k=if k.val=0 then raw.length else 0) ∧
      (ValidSourceFields B → j.val=B.table.states*(B.table.alphabet*B.table.bits)+1) ∧
      (RawSourcePreparedAccepts (rawSourceValidatorThen K) raw ↔
        ValidSourceFields B ∧ BankAccepts K x cap j diagnosticOrigin u) := by
  let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
  let x := listInput raw
  let P := blankSourceLengthDecision
  let T := sourceNumericThen K
  let M := rawSourceValidatorThen K
  obtain ⟨bad,t,ws,as,p,j,hData,hLen,hL,hR,hOK,hFlag,hQ,hW,hM,hN,hStride,hPrefix,hFull,hJ,hKeep,hE,hTrace⟩ :=
    blank_source_length_decision_first h
  have hSame : initial (n:=raw.length) M=mapConfig leftPC (initial P) := rfl
  have hTest := (bounded_compile_from_iff M x cap (initial M)).symm
  rw [hSame] at hTest
  have hGate := compiled_guarded_call_iff P T blankSourceLengthExit
    (fun p => !blankSourceLengthBad p) (fun _ => T.initial) x hE hTrace
  have hEq : (!blankSourceLengthBad p)=true ↔
      B.table.payload.length=B.table.states*(B.table.alphabet*B.table.bits)+B.table.states := by
    rw [hFlag]
    simpa using hOK
  have hStart : RawSourcePreparedAccepts M raw ↔
      B.table.payload.length=B.table.states*(B.table.alphabet*B.table.bits)+B.table.states ∧
        BankAccepts T x cap j diagnosticOrigin t := by
    have he := hTest.trans hGate
    unfold RawSourcePreparedAccepts
    rw [hSame]
    simpa only [hEq,BankAccepts,bankAt] using he
  by_cases hShape : B.table.payload.length=B.table.states*(B.table.alphabet*B.table.bits)+B.table.states
  · have hz : bankNumbers ws initZero=0 := hKeep initZero
      (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
      (by decide) (by decide) (by decide) (by decide)
    obtain ⟨u,zs,k,hData',hLen',hL',hR',hFrame,hPos,hNumeric⟩ :=
      source_numeric_then_frame K h hShape j diagnosticOrigin t ws hL hData
        (by rwa [hLen]) hz hQ hN hM hW hLen
    rw [hLen] at hR' hNumeric
    refine ⟨u,zs,k,hData',hLen'.trans hLen,hL',hR',
      (hFrame _ (by unfold SourceNumericTemp WidthTemporary; decide)).trans hQ,
      (hFrame _ (by unfold SourceNumericTemp WidthTemporary; decide)).trans hW,
      (hFrame _ (by unfold SourceNumericTemp WidthTemporary; decide)).trans hM,
      (hFrame _ (by unfold SourceNumericTemp WidthTemporary; decide)).trans hN,
      ?_,hPos,hStart.trans ((and_iff_right hShape).trans hNumeric)⟩
    exact fun k hs hl hn hq hw hm hN => (hFrame k hn).trans (hKeep k hs hl hq hw hm hN)
  · have hInvalid : ¬ValidSourceFields B := fun hV => hShape hV.2.2.2.1
    exact ⟨t,ws,j,hData,hLen,hL,hR,hQ,hW,hM,hN,
      (fun k hs hl _ hq hw hm hn => hKeep k hs hl hq hw hm hn),fun hV => (hInvalid hV).elim,
      ⟨fun he => (hShape (hStart.mp he).1).elim,fun he => (hInvalid he.1).elim⟩⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
