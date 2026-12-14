import P13.PhysicalCounting.FleischerJackRawWidthFallback
import P13.PhysicalCounting.FleischerJackRawTransitionSweep
import P13.PhysicalCounting.FleischerJackSourceNumericValidator

/-! Connect a real out-of-range transition to the negative output
from a raw blank start. The cell sweep is seeded from the decoded
dimensions and reads only the transition prefix. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value rewindInput rewindExit rewindConfig)
open DiagnosticColumns

def sourceSweepRewind := link rewindInput startPayload rewindExit (fun _ => startPayload.initial)
def sourceSweepHeads := link sourceSweepRewind (fixedAdvance 1)
  (secondExit (advanceExit (C:=1))) (fun _ => 0)
def sourceSweepPrepare :=
  link (bankPlan seedSweepPlan).source sourceSweepHeads (bankPlan seedSweepPlan).exit
    (fun _ => sourceSweepHeads.initial)
def sourceSweepPrepareExit : Fin (virtualControls sourceSweepPrepare)→Bool :=
  secondExit (secondExit (advanceExit (C:=1)))

set_option maxHeartbeats 700000 in
theorem source_sweep_prepare_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker) (hRows : Rows t (b+1) ws)
    (hr : t (b+1+128*ws.length)=marker) (hz : bankNumbers ws initZero=0)
    (hP : bankNumbers ws widthPower=0)
    (hCount : bankNumbers ws initN*bankNumbers ws initM<2^ws.length) :
    let cap := b+1+128*ws.length
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)) (p : Fin (virtualControls sourceSweepPrepare)),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      bankNumbers zs widthPower=bankNumbers ws initN*bankNumbers ws initM ∧
      (∀ k,k≠widthPower → k≠productScratch → bankNumbers zs k=bankNumbers ws k) ∧
      FirstExit sourceSweepPrepare x sourceSweepPrepareExit (bankAt sourceSweepPrepare.initial i b t) as
        (bankAt p 1 (b+1) u) ∧
      BoundedTrace sourceSweepPrepare x cap (bankAt sourceSweepPrepare.initial i b t) as := by
  let cap := b+1+128*ws.length
  let A := bankPlan seedSweepPlan
  have hb : b+1≤cap := by dsimp [cap]; omega
  have hb' : b≤cap := (Nat.le_succ _).trans hb
  have hSafe : bankPlanSafe ws.length seedSweepPlan (bankNumbers ws) := by
    simp (disch := decide) [seedSweepPlan,bankPlanSafe,BankInstruction.safe,hz,hP,hCount]
    decide
  obtain ⟨u,zs,as,p,hData,hLen,hL,hR,hNum,hE,hB⟩ :=
    bank_plan_first seedSweepPlan x i b t ws hl hRows hr hSafe
  have hSeed : bankNumbers zs widthPower=bankNumbers ws initN*bankNumbers ws initM := by
    simp (disch := decide) [hNum,seedSweepPlan,bankPlanEffect,BankInstruction.effect,productNumbers,hP]
  have hKeep (k : Fin 128) (h1 : k≠widthPower) (h2 : k≠productScratch) :
      bankNumbers zs k=bankNumbers ws k := by
    simp [hNum,seedSweepPlan,bankPlanEffect,BankInstruction.effect,productNumbers,
      Function.update_of_ne h1,Function.update_of_ne h2]
  have hRewind := Counter.rewind_first_exit x i b u
  have hRewindB := rewind_bound x (rewindConfig 0 i b u) hb' (List.replicate (i.val+1) 0)
  obtain ⟨hStart,hStartB⟩ := payload_start_first x b u hb'
  let f : Fin 2→Fin 2 := fun _ => startPayload.initial
  have hSwitch : resumeConfig f (rewindConfig (n:=N) 1 0 b u)=bankAt 0 0 b u := rfl
  have hR' := linked_first_exit rewindInput startPayload rewindExit (advanceExit (C:=1))
    f x (0 : Fin 1) hRewind (hSwitch.symm ▸ hStart)
  obtain ⟨hRB',_⟩ := hRewind.chain_bounded rewindInput startPayload rewindExit f x
    (0 : Fin 1) hRewindB (hSwitch.symm ▸ hStartB)
  obtain ⟨hAdvance,hAdvanceB⟩ := fixed_advance_replay (C:=1) x 1 b 1 u 0 (by decide)
  let g : Fin (virtualControls sourceSweepRewind)→Fin 2 := fun _ => 0
  have hSwitch' : resumeConfig g (mapConfig rightPC (bankAt (n:=N) 1 1 b u))=advanceAt 0 1 b u := rfl
  have hHeads := linked_first_exit sourceSweepRewind (fixedAdvance 1) (secondExit (advanceExit (C:=1)))
    (advanceExit (C:=1)) g x (0 : Fin 1) hR' (hSwitch'.symm ▸ hAdvance)
  obtain ⟨hHeadsB,_⟩ := hR'.chain_bounded sourceSweepRewind (fixedAdvance 1) (secondExit (advanceExit (C:=1)))
    g x (0 : Fin 1) hRB' (hSwitch'.symm ▸ hAdvanceB.mono hb)
  let f' : Fin A.controls→Fin (virtualControls sourceSweepHeads) := fun _ => sourceSweepHeads.initial
  have hEntry : resumeConfig f' (bankAt p i b u)=mapConfig leftPC (mapConfig leftPC (rewindConfig 0 i b u)) := rfl
  have hAll := linked_first_exit A.source sourceSweepHeads A.exit (secondExit (advanceExit (C:=1)))
    f' x (0 : Fin 1) hE (hEntry.symm ▸ hHeads)
  obtain ⟨hAllB,_⟩ := hE.chain_bounded A.source sourceSweepHeads A.exit f' x
    (0 : Fin 1) hB (hEntry.symm ▸ hHeadsB)
  exact ⟨u,zs,_,rightPC (rightPC (Fin.last 1)),hData,hLen,hL,hR,hSeed,hKeep,hAll,hAllB⟩

def preparedCellRoute {r : ℕ} (K : SourceWriter r 1) :=
  linkWriter (silentSourceWriter sourceSweepPrepare) (sourceCellOutput footerSweepLayout K)
    sourceSweepPrepareExit (fun _ => (sourceCellOutput footerSweepLayout K).machine.initial)

def rawLengthCellsWriter {r : ℕ} (K : SourceWriter r 1) :=
  rawLengthWriter (preparedCellRoute K)

set_option maxHeartbeats 1000000 in
theorem wrong_cells_raw_source_writes_fallback {r : ℕ} (K : SourceWriter r 1)
    {raw : List Bool} {F : DfaSourceFields} (hp : parseSourceFields raw=some F)
    (hShape : F.table.payload.length=F.table.states*(F.table.alphabet*F.table.bits)+F.table.states)
    (hm : 0<F.table.alphabet) (hw : F.table.bits=tableBitWidth F.table.states)
    (hWrong : ¬FooterCellsInRange F.table) :
    let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
    let x := listInput raw
    let M := compileWriter (rawLengthCellsWriter K)
    let start := unboundedStart M.machine
    (∃ as, Within M.machine x (2*cap+1) start as ∧
      read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits) ∧
    (∀ as, read (unboundedStep M.machine x) start as=none →
      emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits) := by
  let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
  let x := listInput raw
  let L := footerSweepLayout
  let W := sourceCellOutput L K
  let R := preparedCellRoute K
  let M := compileWriter (rawLengthCellsWriter K)
  obtain ⟨bad,t,ws,as,p,j,hData,hLen,hL,hR,hOK,hFlag,hQ,hW,hM,hN,hStride,hPrefix,hFull,hJ,hKeep,hE,hB⟩ :=
    blank_source_length_decision_first hp
  have hGood : blankSourceLengthBad p=false := hFlag.trans (hOK.mpr hShape)
  have hZero : bankNumbers ws initZero=0 := hKeep initZero
    (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
    (by decide) (by decide) (by decide) (by decide)
  have hCounter : bankNumbers ws widthPower=0 := hKeep widthPower
    (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hs,ha,_,_⟩ := source_fields_le_raw_length hp
  have hCountFit : bankNumbers ws initN*bankNumbers ws initM<2^ws.length := by
    rw [hN,hM]
    apply source_count_fits hs ha
    rw [hLen]
    unfold diagnosticRegisterWidth
    omega
  obtain ⟨u,zs,bs,q,hRows',hLen',hL',hR',hCount,hFrame,hExit,hTrace⟩ :=
    source_sweep_prepare_first x j diagnosticOrigin t ws hL hData (by rwa [hLen]) hZero hCounter hCountFit
  have hCap' : diagnosticOrigin+1+128*ws.length=cap := by rw [hLen]; rfl
  rw [hCap'] at hR' hTrace
  have hLenTotal : zs.length=diagnosticRegisterWidth (Length.width raw.length) := hLen'.trans hLen
  have hEdgeFit : (0+F.table.states*F.table.alphabet)*F.table.bits≤raw.length := by
    have he := parsed_source_raw_length hp
    rw [hShape] at he
    rw [Nat.zero_add,Nat.mul_assoc]
    omega
  have hFit : F.table.bits<zs.length := by
    rw [hw,hLenTotal]
    have hSmall : F.table.states-1<2^Length.width raw.length :=
      ((Nat.sub_le _ _).trans hs).trans_lt (Length.fits_width _)
    have hLe := Length.width_min hSmall
    unfold tableBitWidth diagnosticRegisterWidth
    omega
  have hCells : ¬CellsFrom x F.table.states F.table.bits 0 (F.table.states*F.table.alphabet) :=
    fun he => hWrong ((raw_source_transition_cells_exact hp hm hShape).mp he)
  have hZero' : value (column (L.block 0) zs)=0 := (hFrame initZero (by decide) (by decide)).trans hZero
  have hCount' : value (column L.remaining zs)=F.table.states*F.table.alphabet := by
    change bankNumbers zs widthPower=_
    rw [hCount,hN,hM]
  have hState' : value (column L.states zs)=F.table.states := (hFrame initN (by decide) (by decide)).trans hN
  have hWidth' : value (column L.width zs)=F.table.bits := (hFrame initW (by decide) (by decide)).trans hW
  have hCap'' : diagnosticOrigin+1+128*zs.length=cap := by rw [hLenTotal]; rfl
  obtain ⟨⟨cs,hB',hAccept,hOut⟩,_⟩ :=
    malformed_cell_writes_fallback L K x 0 (F.table.states*F.table.alphabet) F.table.states F.table.bits
      1 diagnosticOrigin u zs (by simp) hEdgeFit hZero' hCount' hState' hWidth' hFit
      hL' hRows' (by rwa [hCap'']) hCells
  rw [hCap''] at hB'
  obtain ⟨ds,hTrace',hRead,hWord⟩ := deterministic_binary_output_to_virtual W x
    (bankAt W.machine.initial 1 (diagnosticOrigin+1) u) cs malformedFallbackBits hB' hAccept hOut
  let g : Fin (virtualControls sourceSweepPrepare)→Fin (virtualControls W.machine) := fun _ => W.machine.initial
  have hEnter : resumeConfig g (bankAt (n:=raw.length) q 1 (diagnosticOrigin+1) u)=bankAt W.machine.initial 1 (diagnosticOrigin+1) u := rfl
  have hLeft := hExit.before.link_trace sourceSweepPrepare W.machine sourceSweepPrepareExit g x hTrace
  have hRight := (link_second_trace_iff sourceSweepPrepare W.machine sourceSweepPrepareExit g x _ _).mpr
    (hEnter.symm ▸ hTrace')
  have hBound : BoundedTrace R.machine x cap (bankAt R.machine.initial j diagnosticOrigin t) (bs++0::ds) := by
    apply hLeft.append
    rw [link_first_replay sourceSweepPrepare W.machine sourceSweepPrepareExit g x hExit]
    refine .cons ?_ ?_
    · change diagnosticOrigin+1≤cap
      unfold cap diagnosticOrigin
      omega
    · rw [link_switch sourceSweepPrepare W.machine sourceSweepPrepareExit g x _ 0 hExit.at_end]
      exact hRight
  have hAcc : read (TwoTrack.step R.machine x) (bankAt R.machine.initial j diagnosticOrigin t) (bs++0::ds)=none := by
    change read (TwoTrack.step (link sourceSweepPrepare W.machine sourceSweepPrepareExit g) x)
      (mapConfig leftPC (bankAt sourceSweepPrepare.initial j diagnosticOrigin t)) _=none
    rw [read_append,link_first_replay sourceSweepPrepare W.machine sourceSweepPrepareExit g x hExit,read_cons,
      link_switch sourceSweepPrepare W.machine sourceSweepPrepareExit g x _ 0 hExit.at_end,
      link_second_replay sourceSweepPrepare W.machine sourceSweepPrepareExit g x,hEnter,hRead]
    rfl
  have hEmit := linked_emission (silentSourceWriter sourceSweepPrepare) W sourceSweepPrepareExit g x hExit (0 : Fin 1) ds
  change _ = emission (TwoTrack.step sourceSweepPrepare x) ((silentSourceWriter sourceSweepPrepare).outputAt x)
    (bankAt sourceSweepPrepare.initial j diagnosticOrigin t) bs++
      emission (TwoTrack.step W.machine x) (W.outputAt x) (resumeConfig g (bankAt q 1 (diagnosticOrigin+1) u)) ds at hEmit
  rw [silent_source_emission,hEnter,hWord,List.nil_append] at hEmit
  have hRoute := fallback_verdict_good_trace blankSourceLengthDecision blankSourceLengthExit blankSourceLengthBad
    R x hE hB hGood hBound hAcc hEmit
  have hStart : encode (mapConfig leftPC (initial (n:=raw.length) blankSourceLengthDecision))=
      unboundedStart M.machine := encode_initial (rawLengthCellsWriter K).machine
  rw [hStart] at hRoute
  exact hRoute

end P13.Diagnostics.Indexed.PhysicalAdapter
