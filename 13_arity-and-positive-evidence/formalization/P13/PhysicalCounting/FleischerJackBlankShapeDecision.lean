import P13.PhysicalCounting.FleischerJackSourceLengthCompare

/-! The shape verdict on the actual blank-start source tape, using
the raw parser, physical arithmetic, and reentrant comparison. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

def blankSourceLengthDecision :=
  link blankSourceShape sourceLengthDecision.source blankSourceShapeExit
    (fun _ => sourceLengthDecision.source.initial)

def blankSourceLengthExit :
    Fin (virtualControls blankSourceShape+sourceLengthDecision.controls)→Bool :=
  secondExit sourceLengthDecision.exit

def blankSourceLengthBad (p : Fin (virtualControls blankSourceLengthDecision)) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => true
  | .inr q => sourceLengthBad q

theorem parsed_source_raw_length {raw : List Bool} {B : DfaSourceFields}
    (h : parseSourceFields raw=some B) :
    raw.length=B.table.payload.length+B.table.states+B.table.alphabet+B.table.bits+B.start+4 := by
  rw [← (parse_source_iff raw B).mp h,encode_source_fields_length]

set_option maxHeartbeats 1000000 in
theorem blank_source_length_decision_first {raw : List Bool} {B : DfaSourceFields}
    (h : parseSourceFields raw=some B) :
    let N := raw.length
    let ell := Length.width N
    let cap := 128+128*diagnosticRegisterWidth ell
    let x := listInput raw
    ∃ (bad : Bool) (t : ℕ→Symbol) (ws : List (Row 128)) (as : List (Fin 1))
      (p : Fin (virtualControls blankSourceLengthDecision)) (j : Fin (N+2)),
      Rows t 128 ws ∧ ws.length=diagnosticRegisterWidth ell ∧
      t diagnosticOrigin=marker ∧ t cap=marker ∧
      (bad=false ↔ B.table.payload.length=B.table.states*(B.table.alphabet*B.table.bits)+B.table.states) ∧
      blankSourceLengthBad p=bad ∧
      bankNumbers ws initStartState=B.start ∧ bankNumbers ws initW=B.table.bits ∧
      bankNumbers ws initM=B.table.alphabet ∧ bankNumbers ws initN=B.table.states ∧
      bankNumbers ws strideCol=B.table.alphabet*B.table.bits ∧
      bankNumbers ws payloadLenCol=B.table.states*(B.table.alphabet*B.table.bits) ∧
      bankNumbers ws sourceFullPayload=B.table.states*(B.table.alphabet*B.table.bits)+B.table.states ∧
      j.val=B.table.payload.length+1 ∧
      (∀ k,¬SourceShapeTemp k → ¬SourceLengthTemp k →
        k≠initStartState → k≠initW → k≠initM → k≠initN →
        bankNumbers ws k=if k.val=0 then N else 0) ∧
      FirstExit blankSourceLengthDecision x blankSourceLengthExit (initial blankSourceLengthDecision) as
        (bankAt p j diagnosticOrigin t) ∧
      BoundedTrace blankSourceLengthDecision x cap (initial blankSourceLengthDecision) as := by
  let N := raw.length
  let ell := Length.width N
  let cap := 128+128*diagnosticRegisterWidth ell
  let x := listInput raw
  obtain ⟨t,ws,as,p,j,hData,hLen,hL,hR,hQ,hW,hM,hN,hStride,hPrefix,hFull,hJ,hKeep,hE,hBound⟩ :=
    blank_source_shape_first h
  have hz : bankNumbers ws initZero=0 :=
    hKeep initZero (by unfold SourceShapeTemp; decide) (by decide) (by decide) (by decide) (by decide)
  have hInput : bankNumbers ws 0=N :=
    hKeep 0 (by unfold SourceShapeTemp; decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hs,hm,hw,hq⟩ := source_fields_le_raw_length h
  have hSpace : 4*(Length.width N+1)≤ws.length := by
    rw [hLen]
    change 4*(Length.width raw.length+1)≤9*(Length.width raw.length+2)+4
    omega
  have hFit : sourceExpectedLength (bankNumbers ws)<2^ws.length := by
    unfold sourceExpectedLength
    exact source_expected_fits (hN.symm ▸ hs) (hM.symm ▸ hm) (hW.symm ▸ hw) (hQ.symm ▸ hq)
      (by rw [hFull,hN,hM,hW]) hSpace
  obtain ⟨bad,u,zs,bs,q,hData',hZ,hL',hR',hVerdict,hFlag,hFrame,hCheck,hCheckB⟩ :=
    source_length_decision_first x j diagnosticOrigin t ws hL hData (by rwa [hLen]) hz hFit
  rw [hInput,sourceExpectedLength,hFull,hN,hM,hW,hQ] at hVerdict
  have hResult : bad=false ↔ B.table.payload.length=B.table.states*(B.table.alphabet*B.table.bits)+B.table.states := by
    rw [hVerdict,show N=raw.length from rfl,parsed_source_raw_length h]
    omega
  let f : Fin (virtualControls blankSourceShape)→Fin sourceLengthDecision.controls :=
    fun _ => sourceLengthDecision.source.initial
  have hEntry : resumeConfig f (bankAt p j diagnosticOrigin t)=
      bankAt sourceLengthDecision.source.initial j diagnosticOrigin t := rfl
  rw [hLen] at hR' hCheckB
  have hAll := linked_first_exit blankSourceShape sourceLengthDecision.source blankSourceShapeExit
    sourceLengthDecision.exit f x (0 : Fin 1) hE (hEntry.symm ▸ hCheck)
  obtain ⟨hAllB,_⟩ := hE.chain_bounded blankSourceShape sourceLengthDecision.source
    blankSourceShapeExit f x (0 : Fin 1) hBound (hEntry.symm ▸ hCheckB)
  refine ⟨bad,u,zs,as++0::bs,rightPC q,j,hData',hZ.trans hLen,hL',hR',hResult,?_,
    (hFrame _ (by unfold SourceLengthTemp; decide)).trans hQ,(hFrame _ (by unfold SourceLengthTemp; decide)).trans hW,
    (hFrame _ (by unfold SourceLengthTemp; decide)).trans hM,(hFrame _ (by unfold SourceLengthTemp; decide)).trans hN,
    (hFrame _ (by unfold SourceLengthTemp; decide)).trans hStride,(hFrame _ (by unfold SourceLengthTemp; decide)).trans hPrefix,
    (hFrame _ (by unfold SourceLengthTemp; decide)).trans hFull,hJ,?_,hAll,hAllB⟩
  · simpa [blankSourceLengthBad,rightPC] using hFlag
  · exact fun k hs hl hq hw hm hn => (hFrame k hl).trans (hKeep k hs hq hw hm hn)

end P13.Diagnostics.Indexed.PhysicalAdapter
