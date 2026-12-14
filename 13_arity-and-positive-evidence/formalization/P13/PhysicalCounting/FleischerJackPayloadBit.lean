import P13.PhysicalCounting.FleischerJackDimensions
import P13.PhysicalCounting.FleischerJackExecuteCell
import P13.PhysicalCounting.FleischerJackEmitBit

/-! One full payload step on a prepared bank. The address, source
job, queried cell and output bit are all obtained from actual tape
operations. A persistent ordinal can be advanced by an outer loop. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (value marker)
open DiagnosticColumns

abbrev fjOutputOrdinal : Fin 128 := 96

def fjPayloadCopies : List (Fin 128×Fin 128) :=
  [(fjOutputOrdinal,fjBitRemainderCol),(initZero,fjOutRowCol),(initZero,fjOutLabelCol)]

def fjPayloadPrep := copyRoutine initZero fjPayloadCopies
def fjPayloadCompute := fjPayloadPrep.thenCall
  (fjPayloadDecode.thenCall (fjJobFieldPlan.thenCall fjGuardedEval))

def fjPayloadBitWriter := linkWriter fjPayloadCompute.silentWriter fjEmitReady fjPayloadCompute.stop
  (fun _ => fjEmitReady.machine.initial)

def fjPayloadBitExit : Fin (virtualControls fjPayloadBitWriter.machine)→Bool := secondExit fjEmitReadyExit

structure FjPayloadRegisters (ws : List (Row 128)) (n m idx : ℕ) : Prop where
  rowStride : bankNumbers ws fjRowSpanCol=fjLabels n m*fjWidth n
  outWidth : bankNumbers ws fjOutWidthCol=fjWidth n
  total : bankNumbers ws fjPayloadCount=fjBits n m
  reset0 : bankNumbers ws fjResetLabel0=m*n
  reset1 : bankNumbers ws fjResetLabel1=m*n+1
  last : bankNumbers ws fjLastLayerCol=n-1
  ordinal : bankNumbers ws fjOutputOrdinal=idx
  states : bankNumbers ws fjFooterStates=fjStates n
  labels : bankNumbers ws fjFooterLabels=fjLabels n m

def FjPayloadStable (k : Fin 128) : Prop :=
  k≠fjBitRemainderCol ∧ k≠fjOutRowCol ∧ k≠fjOutLabelCol ∧ k≠fjDivScratchCol ∧ ¬FjJobTemp k ∧
  FjCellStable k ∧ FjBitStable k

instance (k : Fin 128) : Decidable (FjPayloadStable k) := by
  unfold FjPayloadStable FjJobTemp
  infer_instance

theorem FjPayloadRegisters.transport {ws ys : List (Row 128)} {n m idx : ℕ}
    (h : FjPayloadRegisters ws n m idx) (hK : ∀ k,FjPayloadStable k → bankNumbers ys k=bankNumbers ws k) :
    FjPayloadRegisters ys n m idx :=
  ⟨(hK _ (by decide)).trans h.rowStride,(hK _ (by decide)).trans h.outWidth,(hK _ (by decide)).trans h.total,
   (hK _ (by decide)).trans h.reset0,(hK _ (by decide)).trans h.reset1,(hK _ (by decide)).trans h.last,
   (hK _ (by decide)).trans h.ordinal,(hK _ (by decide)).trans h.states,(hK _ (by decide)).trans h.labels⟩

theorem FjSourceRegisters.payload_transport {ws ys : List (Row 128)} {n m q₀ : ℕ}
    (h : FjSourceRegisters ws n m q₀) (hK : ∀ k,FjPayloadStable k → bankNumbers ys k=bankNumbers ws k) :
    FjSourceRegisters ys n m q₀ :=
  ⟨(hK _ (by decide)).trans h.stateCount,(hK _ (by decide)).trans h.letterCount,
   (hK _ (by decide)).trans h.sourceWidth,(hK _ (by decide)).trans h.startState,
   (hK _ (by decide)).trans h.zero,(hK _ (by decide)).trans h.one⟩

set_option maxHeartbeats 2000000 in
theorem fj_payload_bit_first {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (idx b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (hSource : FjSourceRegisters ws n m q₀.val)
    (hP : FjPayloadRegisters ws n m idx) (hIdx : idx<fjBits n m)
    (hInputWidth : tableBitWidth n<ws.length) (hOutWidth : fjWidth n<ws.length)
    (hFit : (encodeDfaSource d q₀ final).length<2^ws.length) (hSize : fjStates n<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    ∃ u out debit pc, WriterCall fjPayloadBitWriter x fjPayloadBitExit (b+1+128*ws.length) debit
      (alignedAt fjPayloadBitWriter.machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u)
      [fjNumericBit n m q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final) idx] ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      (∀ k,FjPayloadStable k → bankNumbers out k=bankNumbers ws k) := by
  let x := dfaSourceInput d q₀ final
  obtain ⟨tA,hA,hDataA,hLA,hRA⟩ := copy_routine_first initZero fjPayloadCopies x 0 b t ws hL hRows hR
  let wA := runCopies fjPayloadCopies ws
  have hLenA : wA.length=ws.length := runCopies_length _ _
  have cp (r s : Fin 128) (h : copyOrigin fjPayloadCopies r=s) :
      bankNumbers wA r=bankNumbers ws s :=
    congrArg value ((runCopies_column fjPayloadCopies ws r).trans (congrArg (fun k => column k ws) h))
  have hKeepA (k : Fin 128) (h0 : k≠fjBitRemainderCol) (h1 : k≠fjOutRowCol) (h2 : k≠fjOutLabelCol) :
      bankNumbers wA k=bankNumbers ws k :=
    cp _ _ (by simp [copyOrigin,fjPayloadCopies,h0,h1,h2])
  obtain ⟨tB,wB,hB,hDataB,hLenB,hRow,hRowLt,hLabel,hLabelLt,hBit,hBitLt,hKeepB,hLB,hRB⟩ :=
    physical_fj_payload_index_first x 0 b tA wA n m idx hIdx
      ((hKeepA _ (by decide) (by decide) (by decide)).trans hP.rowStride)
      ((hKeepA _ (by decide) (by decide) (by decide)).trans hP.outWidth)
      ((cp fjBitRemainderCol fjOutputOrdinal (by decide)).trans hP.ordinal)
      ((hKeepA _ (by decide) (by decide) (by decide)).trans hSource.one)
      ((cp fjOutRowCol initZero (by decide)).trans hSource.zero)
      ((cp fjOutLabelCol initZero (by decide)).trans hSource.zero)
      hLA hDataA (by rwa [hLenA])
  let p : Fin (n*n+1) := ⟨bankNumbers wB fjOutRowCol,hRowLt⟩
  let a : Fin (m*n+2) := ⟨bankNumbers wB fjOutLabelCol,hLabelLt⟩
  have keepB (k : Fin 128) (h0 : k≠fjBitRemainderCol) (h1 : k≠fjOutRowCol)
      (h2 : k≠fjOutLabelCol) (h3 : k≠fjDivScratchCol) :
      bankNumbers wB k=bankNumbers ws k :=
    (hKeepB k h0 h1 h2 h3).trans (hKeepA k h0 h1 h2)
  have hBStable (k : Fin 128) (hk : FjPayloadStable k) : bankNumbers wB k=bankNumbers ws k :=
    keepB k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1
  have hSB := hSource.payload_transport hBStable
  have hPB := hP.transport hBStable
  have hLenB' := hLenB.trans hLenA
  obtain ⟨tC,wC,hC,hDataC,hLenC,hQ,hK,hA',hJ,hKeepC,hLC,hRC⟩ :=
    fj_job_fields_first x 0 b tB wB n p.val a.val (Nat.zero_lt_of_lt q₀.isLt) hSB.stateCount
      hSB.zero hSB.one rfl rfl hLB hDataB (by rwa [hLenB])
  have hCStable (k : Fin 128) (hk : FjPayloadStable k) : bankNumbers wC k=bankNumbers ws k :=
    (hKeepC k hk.2.2.2.2.1).trans (hBStable k hk)
  have hSC := hSource.payload_transport hCStable
  have hPC := hP.transport hCStable
  have hGuard : FjJobGuardValues wC n m p.val a.val :=
    ⟨hSC.zero,hKeepC _ (by unfold FjJobTemp; decide),hKeepC _ (by unfold FjJobTemp; decide),
      hPC.reset0,hPC.reset1,hK,hJ,hPC.last⟩
  have hLenC' := hLenC.trans hLenB'
  obtain ⟨tD,wD,f,hD,hDataD,hLenD,hLD,hRD,hVal,hKeepD⟩ :=
    fj_guarded_cell_first d q₀ final p a b tC wC hSC hGuard hQ hA'
      (by rwa [hLenC']) (by rwa [hLenC']) (by rwa [hLenC']) hLC hDataC (by rwa [hLenC])
  have hDStable (k : Fin 128) (hk : FjPayloadStable k) : bankNumbers wD k=bankNumbers ws k :=
    (hKeepD k hk.2.2.2.2.2.1).trans (hCStable k hk)
  have hSD := hSource.payload_transport hDStable
  have hLenD' := hLenD.trans hLenC'
  let bit := bankNumbers wB fjBitRemainderCol
  have hBitD : bankNumbers wD fjBitRemainderCol=bit := by
    rw [hKeepD _ (by decide),hKeepC _ (by unfold FjJobTemp; decide)]
  obtain ⟨u,out,g,pc,hE,hDataE,hLenE,hLE,hRE,hKeepE⟩ :=
    fj_emit_bit_first x 0 b tD wD bit hSD.zero hSD.one hBitD
      (by rw [hLenD']; exact hBitLt.trans hOutWidth) hLD hDataD (by rwa [hLenD])
  rw [hLenA] at hB
  rw [hLenB'] at hC
  rw [hLenC'] at hD
  rw [hLenD'] at hE hRE
  obtain ⟨mid,hCall⟩ := (hA.then (hB.then (hC.then hD))).silent_call
  have hBoth := WriterCall.link (resume:=fun _ => fjEmitReady.machine.initial) 0 hCall hE
  have hWrite : (bankNumbers wD fjCellColumn).testBit bit=
      fjNumericBit n m q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final) idx := by
    rw [hVal]
    unfold fjNumericBit
    have hp : p.val=idx/(fjLabels n m*fjWidth n) := hRow
    have ha : a.val=(idx%(fjLabels n m*fjWidth n))/fjWidth n := hLabel
    have hb : bit=(idx%(fjLabels n m*fjWidth n))%fjWidth n := hBit
    dsimp only
    rw [←hp,←ha,←hb,FleischerJack.numeric_cell_value]
  rw [hWrite] at hBoth
  exact ⟨u,out,_,rightPC pc,hBoth,hDataE,hLenE.trans hLenD',hLE,hRE,
    fun k hk => (hKeepE k hk.2.2.2.2.2.2).trans (hDStable k hk)⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
