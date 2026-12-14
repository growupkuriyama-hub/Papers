import P13.PhysicalCounting.FleischerJackSourceShapeValues

/-! Run the physical header loader and source arithmetic in one
blank-start program. This preparation works for all parsed headers,
including ones whose numeric fields will fail validation. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

def blankSourceShape := link blankDfaSource sourceShapeBank.source blankDfaSourceExit
  (fun _ => sourceShapeBank.source.initial)

def blankSourceShapeExit :
    Fin (virtualControls blankDfaSource+sourceShapeBank.controls)→Bool :=
  secondExit sourceShapeBank.exit

theorem encode_source_fields_length (B : DfaSourceFields) :
    (encodeSourceFields B).length=B.table.payload.length+B.table.states+
      B.table.alphabet+B.table.bits+B.start+4 := by
  simp only [encodeSourceFields,List.length_append,footer_length,List.length_cons,List.length_replicate,
    sepWidth,sepAlphabet,sepStates]
  omega

theorem source_fields_le_raw_length {raw : List Bool} {B : DfaSourceFields}
    (h : parseSourceFields raw=some B) :
    B.table.states≤raw.length ∧ B.table.alphabet≤raw.length ∧
      B.table.bits≤raw.length ∧ B.start≤raw.length := by
  have hLength := congrArg List.length ((parse_source_iff raw B).mp h)
  rw [encode_source_fields_length] at hLength
  omega

theorem blank_source_shape_first {raw : List Bool} {B : DfaSourceFields}
    (h : parseSourceFields raw=some B) :
    let N := raw.length
    let ell := Length.width N
    let cap := 128+128*diagnosticRegisterWidth ell
    let x := listInput raw
    ∃ (t : ℕ→Symbol) (ws : List (Row 128)) (as : List (Fin 1))
      (p : Fin (virtualControls blankSourceShape)) (j : Fin (N+2)),
      Rows t 128 ws ∧ ws.length=diagnosticRegisterWidth ell ∧
      t diagnosticOrigin=marker ∧ t cap=marker ∧
      bankNumbers ws initStartState=B.start ∧ bankNumbers ws initW=B.table.bits ∧
      bankNumbers ws initM=B.table.alphabet ∧ bankNumbers ws initN=B.table.states ∧
      bankNumbers ws strideCol=B.table.alphabet*B.table.bits ∧
      bankNumbers ws payloadLenCol=B.table.states*(B.table.alphabet*B.table.bits) ∧
      bankNumbers ws sourceFullPayload=B.table.states*(B.table.alphabet*B.table.bits)+B.table.states ∧
      j.val=B.table.payload.length+1 ∧
      (∀ k,¬SourceShapeTemp k → k≠initStartState → k≠initW → k≠initM → k≠initN →
        bankNumbers ws k=if k.val=0 then N else 0) ∧
      FirstExit blankSourceShape x blankSourceShapeExit (initial blankSourceShape) as
        (bankAt p j diagnosticOrigin t) ∧
      BoundedTrace blankSourceShape x cap (initial blankSourceShape) as := by
  let N := raw.length
  let ell := Length.width N
  let cap := 128+128*diagnosticRegisterWidth ell
  let x := listInput raw
  obtain ⟨t,ws,as,p,j,hRows,hLen,hLeft,hRight,hQ,hW,hM,hN,hJ,hInit,hHeader,hBound⟩ :=
    blank_parsed_source_fields_first h
  obtain ⟨hs,hm,hw,_⟩ := source_fields_le_raw_length h
  have hR : t (diagnosticOrigin+1+128*ws.length)=marker := by
    rw [hLen]
    exact hRight
  have hZero : bankNumbers ws initZero=0 := hInit _ (by decide) (by decide) (by decide) (by decide)
  have hSpace : 3*Length.width N+1≤ws.length := by
    rw [hLen]
    change 3*Length.width raw.length+1≤9*(Length.width raw.length+2)+4
    omega
  change bankNumbers ws initN=B.table.states at hN
  change bankNumbers ws initM=B.table.alphabet at hM
  change bankNumbers ws initW=B.table.bits at hW
  change bankNumbers ws initStartState=B.start at hQ
  obtain ⟨u,zs,bs,q,hData,hZ,hL,hR,hStride,hPrefix,hFull,hFrame,hExit,hReplay⟩ :=
    source_shape_bank_first x j diagnosticOrigin t ws hLeft hRows hR hZero
      (by rw [hN]; exact hs) (by rw [hM]; exact hm) (by rw [hW]; exact hw) hSpace
  rw [hLen] at hR hReplay
  let f : Fin (virtualControls blankDfaSource)→Fin sourceShapeBank.controls :=
    fun _ => sourceShapeBank.source.initial
  have hEntry : resumeConfig f (bankAt p j diagnosticOrigin t)=
      bankAt sourceShapeBank.source.initial j diagnosticOrigin t := rfl
  have hAll := linked_first_exit blankDfaSource sourceShapeBank.source blankDfaSourceExit
    sourceShapeBank.exit f x (0 : Fin 1) hHeader (hEntry.symm ▸ hExit)
  obtain ⟨hAllB,_⟩ := hHeader.chain_bounded blankDfaSource sourceShapeBank.source
    blankDfaSourceExit f x (0 : Fin 1) hBound (hEntry.symm ▸ hReplay)
  refine ⟨u,zs,as++0::bs,rightPC q,j,hData,hZ.trans hLen,hL,hR,
    (hFrame _ (by unfold SourceShapeTemp; decide)).trans hQ,(hFrame _ (by unfold SourceShapeTemp; decide)).trans hW,
    (hFrame _ (by unfold SourceShapeTemp; decide)).trans hM,(hFrame _ (by unfold SourceShapeTemp; decide)).trans hN,
    ?_,?_,?_,hJ,?_,hAll,hAllB⟩
  · exact hStride.trans (congrArg₂ (·*·) hM hW)
  · exact hPrefix.trans (congrArg₂ (·*·) hN (congrArg₂ (·*·) hM hW))
  · exact hFull.trans (congrArg₂ (·+·) (congrArg₂ (·*·) hN (congrArg₂ (·*·) hM hW)) hN)
  · exact fun k ht hq hw hm hn => (hFrame k ht).trans (hInit k hq hw hm hn)

end P13.Diagnostics.Indexed.PhysicalAdapter
