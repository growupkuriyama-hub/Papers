import P13.PhysicalCounting.FleischerJackWidthWriterGeneric

/-! The cell gate with both output outcomes. Start from the width
stage's caller bank, reinitialize its scratch columns, and pass the
same source header to a writer only after every transition is in range. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)
open DiagnosticColumns

theorem silent_writer_chain_virtual {q r N cap : ℕ} (A : Source q 1) (K : SourceWriter r 1)
    (stop : Fin q→Bool) (x : Fin N→Bool) {p s : Config q N} {as bs : List (Fin 1)}
    (hE : FirstExit A x stop p as s) (hB : BoundedTrace A x cap p as)
    (out : List Bool)
    (hTailB : BoundedTrace K.machine x cap (resumeConfig (fun (_ : Fin q) => K.machine.initial) s) bs)
    (hTail : read (TwoTrack.step K.machine x) (resumeConfig (fun (_ : Fin q) => K.machine.initial) s) bs=none)
    (hO : emission (TwoTrack.step K.machine x) (K.outputAt x)
      (resumeConfig (fun (_ : Fin q) => K.machine.initial) s) bs=out) :
    let U := linkWriter (silentSourceWriter A) K stop (fun _ => K.machine.initial)
    let start := mapConfig leftPC p
    ∃ cs, BoundedTrace U.machine x cap start cs ∧ read (TwoTrack.step U.machine x) start cs=none ∧
      emission (TwoTrack.step U.machine x) (U.outputAt x) start cs=out := by
  let W := silentSourceWriter A
  let g : Fin q→Fin r := fun _ => K.machine.initial
  let U := linkWriter W K stop g
  obtain ⟨hWithin,hRead,hOut⟩ := linked_writer_accepting_binary W K stop g x (0 : Fin 1) hE hB hTail hTailB
  change _ = emission (TwoTrack.step A x) (W.outputAt x) p as++
    emission (TwoTrack.step K.machine x) (K.outputAt x) (resumeConfig g s) bs at hOut
  rw [silent_source_emission,hO,List.nil_append] at hOut
  exact deterministic_binary_output_to_virtual U x (mapConfig leftPC p) _ out hWithin hRead hOut

def checkedCellWriter {r : ℕ} (K : SourceWriter r 1) :=
  let A := bankPlan clearWidthPlan
  let W := preparedCellRoute (retreatSourceWriter K)
  linkWriter (silentSourceWriter A.source) W A.exit (fun _ => W.machine.initial)

private theorem raw_cell_sweep_untouched (k : Fin 128) (h0 : k≠initZero)
    (h1 : k≠widthStateArg) (h2 : k≠widthLo) (h3 : k≠widthHi) :
    k∉Set.range sweepSelection := by
  rintro ⟨j,hj⟩
  fin_cases j
  exacts [h0 hj.symm,h1 hj.symm,h2 hj.symm,h3 hj.symm]

set_option maxHeartbeats 1400000 in
theorem raw_cell_writer_on_bank {r : ℕ} (K : SourceWriter r 1)
    {raw : List Bool} {F : DfaSourceFields} (hp : parseSourceFields raw=some F)
    (hShape : parsedShapeOK F) (hDomain : parsedDomainOK F) (hCanon : parsedWidthOK F)
    (j : Fin (raw.length+2)) (t : ℕ→Symbol) (ws : List (Row 128))
    (hPrep : RawContinuationShape raw F t ws) (out : List Bool)
    (hK : FooterCellsInRange F.table → ∀ t' ws' (i : Fin (raw.length+2)), RawContinuationShape raw F t' ws' →
      let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
      let x := listInput raw
      let p := bankAt K.machine.initial i diagnosticOrigin t'
      ∃ bs, BoundedTrace K.machine x cap p bs ∧ read (TwoTrack.step K.machine x) p bs=none ∧
        emission (TwoTrack.step K.machine x) (K.outputAt x) p bs=out) :
    let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
    let x := listInput raw
    let W := checkedCellWriter K
    let p := bankAt W.machine.initial j diagnosticOrigin t
    let wanted := if FooterCellsInRange F.table then out else malformedFallbackBits
    ∃ bs, BoundedTrace W.machine x cap p bs ∧ read (TwoTrack.step W.machine x) p bs=none ∧
      emission (TwoTrack.step W.machine x) (W.outputAt x) p bs=wanted := by
  let b := diagnosticOrigin
  let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
  let x := listInput raw
  let L := footerSweepLayout
  let U := retreatSourceWriter K
  let S := sourceCellOutput L U
  let P := preparedCellRoute U
  let A := bankPlan clearWidthPlan
  let wanted := if FooterCellsInRange F.table then out else malformedFallbackBits
  obtain ⟨hRows,hLen,hL,hR,hQ,hN,hM,hW,hZ,hO⟩ := hPrep
  have hSafe : bankPlanSafe ws.length clearWidthPlan (bankNumbers ws) := by
    simp [clearWidthPlan,bankPlanSafe,BankInstruction.safe]
  obtain ⟨u,us,as,p,hData,hLenA,hLA,hRA,hNum,hEA,hBA⟩ :=
    bank_plan_first clearWidthPlan x j b t ws hL hRows hR hSafe
  have hTmp (k : Fin 128) :
      bankNumbers us k=if WidthTemporary k then 0 else bankNumbers ws k := by
    rw [hNum,clear_width_effect _ hZ]
  have hKeepA (k : Fin 128) (hk : ¬WidthTemporary k) : bankNumbers us k=bankNumbers ws k := by
    rw [hTmp,if_neg hk]
  have hZeroA := (hKeepA initZero (by unfold WidthTemporary; decide)).trans hZ
  have hPowerA : bankNumbers us widthPower=0 := by
    rw [hTmp,if_pos (.inr (.inr (.inr (.inl rfl))))]
  obtain ⟨hs,hm,_,_⟩ := source_fields_le_raw_length hp
  have hNA := (hKeepA initN (by unfold WidthTemporary; decide)).trans hN
  have hMA := (hKeepA initM (by unfold WidthTemporary; decide)).trans hM
  have hCount : bankNumbers us initN*bankNumbers us initM<2^us.length := by
    rw [hNA,hMA]
    apply source_count_fits hs hm
    rw [hLenA,hLen]
    unfold diagnosticRegisterWidth
    omega
  obtain ⟨v,vs,bs,q,hDataB,hLenB,hLB,hRB,hCountB,hKeepB,hEB,hBB⟩ :=
    source_sweep_prepare_first x j b u us hLA hData (by rwa [hLenA]) hZeroA hPowerA hCount
  have hLenB' := hLenB.trans (hLenA.trans hLen)
  have hCapB : b+1+128*us.length=cap := by rw [hLenA,hLen]; rfl
  have hCapV : b+1+128*vs.length=cap := by rw [hLenB',show b=127 from rfl]
  rw [hCapB] at hRB hBB
  have hCapA : b+1+128*ws.length=cap := by rw [hLen]; rfl
  rw [hCapA] at hBA
  have hFits : F.table.bits<vs.length := by
    rw [hCanon,hLenB']
    have hSmall : F.table.states-1<2^Length.width raw.length :=
      ((Nat.sub_le _ _).trans hs).trans_lt (Length.fits_width _)
    have hLe := Length.width_min hSmall
    unfold tableBitWidth diagnosticRegisterWidth
    omega
  have hEnd : (0+F.table.states*F.table.alphabet)*F.table.bits≤raw.length := by
    have he := parsed_source_raw_length hp
    rw [hShape] at he
    rw [Nat.zero_add,Nat.mul_assoc]
    omega
  have hZeroB : value (column (L.block 0) vs)=0 := (hKeepB initZero (by decide) (by decide)).trans hZeroA
  have hRemaining : value (column L.remaining vs)=F.table.states*F.table.alphabet := by
    change bankNumbers vs widthPower=_
    rw [hCountB,hNA,hMA]
  have hStates : value (column L.states vs)=F.table.states := (hKeepB initN (by decide) (by decide)).trans hNA
  have hWidth : value (column L.width vs)=F.table.bits := (hKeepB initW (by decide) (by decide)).trans
    ((hKeepA initW (by unfold WidthTemporary; decide)).trans hW)
  obtain ⟨cs,z,zs,k,pc,_,hEC,hBC,hFlag,_,hDataC,hLenC,hLC,hRC,hZeroC,hFrameC⟩ :=
    physical_cell_sweep_first L x 0 (F.table.states*F.table.alphabet) F.table.states F.table.bits
      1 b v vs (by simp) hEnd hZeroB hRemaining hStates hWidth hFits hLB hDataB (by rwa [hCapV])
  rw [hCapV] at hBC hRC
  have hCells := raw_source_transition_cells_exact hp hDomain.2 hShape
  have hBCap : b+1≤cap := by rw [←hCapV]; exact Nat.le_add_right ..
  have hRoute : ∃ ds, BoundedTrace S.machine x cap (bankAt S.machine.initial 1 (b+1) v) ds ∧
      read (TwoTrack.step S.machine x) (bankAt S.machine.initial 1 (b+1) v) ds=none ∧
      emission (TwoTrack.step S.machine x) (S.outputAt x) (bankAt S.machine.initial 1 (b+1) v) ds=wanted := by
    let D := drive (sweepDriver L)
    have hEC' : FirstExit D x (nodeExit sweepStop) (bankAt D.initial 1 (b+1) v) cs (bankAt pc k (b+1) z) := hEC
    by_cases hf : FooterCellsInRange F.table
    · have hStep : (!sweepFlag pc)=false := by simp [hFlag.mpr (hCells.mpr hf)]
      have hFrame (k : Fin 128) (hTmp' : ¬WidthTemporary k) (hZ' : k≠initZero) (hP : k≠productScratch) :
          bankNumbers zs k=bankNumbers ws k := by
        have h1 : k≠widthStateArg := fun h => hTmp' (.inl h)
        have h2 : k≠widthLo := fun h => hTmp' (.inr (.inl h))
        have h3 : k≠widthHi := fun h => hTmp' (.inr (.inr (.inl h)))
        have h4 : k≠widthPower := fun h => hTmp' (.inr (.inr (.inr (.inl h))))
        exact (congrArg value (hFrameC k h4 (raw_cell_sweep_untouched k hZ' h1 h2 h3))).trans
          ((hKeepB k h4 hP).trans (hKeepA k hTmp'))
      have hPrep' : RawContinuationShape raw F z zs := by
        refine ⟨hDataC,hLenC.trans hLenB',hLC,by rw [hLenC,hCapV]; exact hRC,?_,?_,?_,?_,?_,?_⟩
        · exact (hFrame _ (by unfold WidthTemporary; decide) (by decide) (by decide)).trans hQ
        · exact (hFrame _ (by unfold WidthTemporary; decide) (by decide) (by decide)).trans hN
        · exact (hFrame _ (by unfold WidthTemporary; decide) (by decide) (by decide)).trans hM
        · exact (hFrame _ (by unfold WidthTemporary; decide) (by decide) (by decide)).trans hW
        · exact (congrArg value hZeroC).trans hZeroB
        · exact (hFrame _ (by unfold WidthTemporary; decide) (by decide) (by decide)).trans hO
      obtain ⟨ds,hB',hA,hO'⟩ := hK hf z zs k hPrep'
      obtain ⟨es,hC,hD,hV⟩ := retreat_source_writer_output K x k b z hBCap hB' hA hO'
      obtain ⟨⟨ks,hT,hRead,hWord⟩,_⟩ :=
        fallback_verdict_good_trace D (nodeExit sweepStop) (fun p => !sweepFlag p) U x
          hEC' hBC hStep hC hD hV
      simp only [wanted,hf,if_pos]
      exact deterministic_binary_output_to_virtual S x (bankAt S.machine.initial 1 (b+1) v)
        ks out hT hRead hWord
    · have hFail : (!sweepFlag pc)=true := by
        cases he : sweepFlag pc
        · rfl
        · exact (hf (hCells.mp (hFlag.mp he))).elim
      obtain ⟨⟨ks,hT,hRead,hWord⟩,_⟩ :=
        fallback_verdict_bad_trace D (nodeExit sweepStop) (fun p => !sweepFlag p) U x
          hEC' hBC hBCap hFail
      simp only [wanted,hf,if_neg]
      exact deterministic_binary_output_to_virtual S x (bankAt S.machine.initial 1 (b+1) v)
        ks malformedFallbackBits hT hRead hWord
  obtain ⟨ds,hT,hA,hO'⟩ := hRoute
  obtain ⟨es,hTrace,hRead,hOut⟩ := silent_writer_chain_virtual sourceSweepPrepare S sourceSweepPrepareExit x
    hEB hBB wanted hT hA hO'
  exact silent_writer_chain_virtual A.source P A.exit x hEA hBA wanted hTrace hRead hOut

end P13.Diagnostics.Indexed.PhysicalAdapter
