import P13.PhysicalCounting.FleischerJackPayloadBit
import P13.PhysicalWriterLoop

/-! Increment the persistent output ordinal after a genuine bit
write and derive the restart/finish tag by a physical guard.
The tag carries no saved tape or output. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (value marker)
open DiagnosticColumns

def fjBump : BankPhase := bankPlan [.inc fjOutputOrdinal]
def fjBumpAligned := alignedBankPhase fjBump
def fjCycleGuardPlan : List (RegisterTest 128) := [(fjOutputOrdinal,fjPayloadCount,false)]
def fjCycleTest := guardRoutine initZero fjCycleGuardPlan

def fjCycleAfter := fjBumpAligned.thenCall fjCycleTest
def fjPayloadCycle := linkWriter fjPayloadBitWriter fjCycleAfter.silentWriter fjPayloadBitExit
  (fun _ => fjCycleAfter.code.initial)
def fjPayloadCycleExit : Fin (virtualControls fjPayloadCycle.machine)→Bool := secondExit fjCycleAfter.stop

def fjMoreTag (k : Fin fjCycleTest.control) : Bool :=
  fjCycleTest.stop k && guardTag fjCycleGuardPlan k

def fjFinishTag (k : Fin fjCycleTest.control) : Bool :=
  fjCycleTest.stop k && !guardTag fjCycleGuardPlan k

def fjCycleAgain : Fin (virtualControls fjPayloadCycle.machine)→Bool := secondExit (secondExit fjMoreTag)
def fjCycleDone : Fin (virtualControls fjPayloadCycle.machine)→Bool := secondExit (secondExit fjFinishTag)

private theorem second_exit_or {q r : ℕ} (f g : Fin r→Bool) (p : Fin (q+r)) :
    (secondExit f p || secondExit g p) = secondExit (fun j => f j || g j) p := by
  unfold secondExit
  cases finSumFinEquiv.symm p <;> rfl

theorem fj_cycle_exit_partition : (fun p => fjCycleAgain p || fjCycleDone p)=fjPayloadCycleExit := by
  have hLeaf : (fun p => fjMoreTag p || fjFinishTag p)=fjCycleTest.stop := by
    funext p
    unfold fjMoreTag fjFinishTag
    cases fjCycleTest.stop p <;> cases guardTag fjCycleGuardPlan p <;> rfl
  funext p
  change (secondExit (secondExit fjMoreTag) p || secondExit (secondExit fjFinishTag) p) =
    secondExit (secondExit fjCycleTest.stop) p
  rw [second_exit_or]
  have hMiddle : (fun k : Fin fjCycleAfter.control => secondExit fjMoreTag k || secondExit fjFinishTag k)=
      secondExit fjCycleTest.stop := by
    funext k
    rw [second_exit_or,hLeaf]
  exact congrArg (fun f : Fin fjCycleAfter.control→Bool =>
    secondExit (q:=virtualControls fjPayloadBitWriter.machine) f p) hMiddle

def fjPayloadLoop := loopWriter fjPayloadCycle fjCycleAgain

theorem fj_payload_increment_first {N : ℕ} (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (h0 : bankNumbers ws initZero=0)
    (hFit : bankNumbers ws fjOutputOrdinal+1<2^ws.length)
    (hL : t b=marker) (hData : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit, AlignedRun fjBumpAligned x i (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjOutputOrdinal=bankNumbers ws fjOutputOrdinal+1 ∧
      (∀ k,k≠fjOutputOrdinal → bankNumbers out k=bankNumbers ws k) := by
  have hSafe : bankPlanSafe ws.length [.inc fjOutputOrdinal] (bankNumbers ws) := ⟨⟨h0,hFit⟩,trivial⟩
  obtain ⟨u,out,debit,hRun,hRows,hLen,hL,hR,hNums⟩ :=
    aligned_bank_phase_first (P:=fun w v => bankPlanSafe w [.inc fjOutputOrdinal] v)
      (F:=bankPlanEffect [.inc fjOutputOrdinal]) (bank_plan_first [.inc fjOutputOrdinal])
      x i b t ws hL hData hR hSafe
  refine ⟨u,out,debit,hRun,hRows,hLen,hL,hR,?_,?_⟩
  · simp [hNums,bankPlanEffect,BankInstruction.effect]
  · intro k hk
    simp [hNums,bankPlanEffect,BankInstruction.effect,hk]

theorem FjPayloadRegisters.bump {ws ys : List (Row 128)} {n m idx : ℕ}
    (h : FjPayloadRegisters ws n m idx) (hNext : bankNumbers ys fjOutputOrdinal=idx+1)
    (hK : ∀ k,k≠fjOutputOrdinal → bankNumbers ys k=bankNumbers ws k) :
    FjPayloadRegisters ys n m (idx+1) :=
  ⟨(hK _ (by decide)).trans h.rowStride,(hK _ (by decide)).trans h.outWidth,(hK _ (by decide)).trans h.total,
    (hK _ (by decide)).trans h.reset0,(hK _ (by decide)).trans h.reset1,(hK _ (by decide)).trans h.last,hNext,
    (hK _ (by decide)).trans h.states,(hK _ (by decide)).trans h.labels⟩

theorem FjSourceRegisters.bump {ws ys : List (Row 128)} {n m start : ℕ}
    (h : FjSourceRegisters ws n m start)
    (hK : ∀ k,k≠fjOutputOrdinal → bankNumbers ys k=bankNumbers ws k) :
    FjSourceRegisters ys n m start :=
  ⟨(hK _ (by decide)).trans h.stateCount,(hK _ (by decide)).trans h.letterCount,
    (hK _ (by decide)).trans h.sourceWidth,(hK _ (by decide)).trans h.startState,
    (hK _ (by decide)).trans h.zero,(hK _ (by decide)).trans h.one⟩

private theorem fj_guard_bit (ws : List (Row 128)) (n m idx : ℕ) (h : FjPayloadRegisters ws n m idx) :
    fjCycleGuardPlan.all (registerTest ws)=decide (idx≠fjBits n m) := by
  have hh : ∀ k, value (column k ws)=bankNumbers ws k := fun _ => rfl
  simp [fjCycleGuardPlan,registerTest,hh,h.ordinal,h.total]

theorem fj_actual_loop_test {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (n m idx : ℕ) (h : FjPayloadRegisters ws n m idx)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ (u : ℕ→Symbol) (pc : Fin fjCycleTest.control),
      WriterCall fjCycleTest.silentWriter x fjCycleTest.stop (b+1+128*ws.length)
        (4*(128*ws.length)+3) (alignedAt fjCycleTest.code.initial i (b+1) t) (alignedAt pc i (b+1) u) [] ∧
      fjMoreTag pc=decide (idx≠fjBits n m) ∧ fjFinishTag pc=decide (idx=fjBits n m) ∧ u=t := by
  let D := guardDriver initZero fjCycleGuardPlan
  let g := guardReturn fjCycleGuardPlan (fjCycleGuardPlan.all (registerTest ws))
  let pc := drivePC g ((D.cmd g).macro (c:=1)).initial
  obtain ⟨as,u,hTime,hB,hE,hData,hFrame⟩ := guard_first initZero fjCycleGuardPlan x i b t ws hL hRows hR
  have hT : u=t := guard_unchanged_tape hRows hData hFrame
  have hS : fjCycleTest.stop pc=true := by
    have hg := hE.at_end
    exact hg
  have hG : guardTag fjCycleGuardPlan pc=decide (idx≠fjBits n m) :=
    (guard_tag_exact fjCycleGuardPlan _ _).trans (fj_guard_bit ws n m idx h)
  have hSilent : emission (TwoTrack.step fjCycleTest.silentWriter.machine x)
      (fjCycleTest.silentWriter.outputAt x) (alignedAt fjCycleTest.code.initial i (b+1) t) as=[] := by
    exact silent_emission fjCycleTest.silentWriter x _ as (fun _ _ _ _ => rfl)
  refine ⟨u,pc,⟨⟨as,?_,hE,hB,hSilent⟩⟩,?_,?_,hT⟩
  · simpa [fjCycleGuardPlan] using hTime
  · simp [fjMoreTag,hS,hG]
  · simp [fjFinishTag,hS,hG]

private theorem silent_aligned_link (A B : AlignedRoutine) :
    linkWriter A.silentWriter B.silentWriter A.stop (fun _ => B.code.initial) =
      (A.thenCall B).silentWriter := by
  unfold linkWriter AlignedRoutine.silentWriter AlignedRoutine.thenCall
  congr
  funext pc i b a
  cases finSumFinEquiv.symm pc <;> simp

set_option maxHeartbeats 1500000 in
theorem fj_payload_cycle_first {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (idx b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (hS : FjSourceRegisters ws n m q₀.val)
    (hP : FjPayloadRegisters ws n m idx) (hIdx : idx<fjBits n m)
    (hWI : tableBitWidth n<ws.length) (hWO : fjWidth n<ws.length)
    (hFit : (encodeDfaSource d q₀ final).length<2^ws.length) (hSize : fjStates n<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    ∃ u out debit pc, WriterCall fjPayloadCycle x (fun k => fjCycleAgain k || fjCycleDone k) (b+1+128*ws.length)
      debit (alignedAt fjPayloadCycle.machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u)
      [fjNumericBit n m q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final) idx] ∧
      fjCycleAgain pc=decide (idx+1≠fjBits n m) ∧ fjCycleDone pc=decide (idx+1=fjBits n m) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      FjSourceRegisters out n m q₀.val ∧ FjPayloadRegisters out n m (idx+1) := by
  let x := dfaSourceInput d q₀ final
  obtain ⟨tA,wA,e,pcA,hA,hDataA,hLenA,hLA,hRA,hKeepA⟩ :=
    fj_payload_bit_first d q₀ final idx b t ws hS hP hIdx hWI hWO hFit hSize hL hRows hR
  have hSA := hS.payload_transport hKeepA
  have hPA := hP.transport hKeepA
  have hCap : bankNumbers wA fjOutputOrdinal+1<2^wA.length := by
    rw [hPA.ordinal]
    exact (Nat.succ_le_of_lt hIdx).trans_lt (hPA.total ▸ column_value_fits fjPayloadCount wA)
  obtain ⟨tB,wB,f,hB,hDataB,hLenB,hLB,hRB,hInc,hKeepB⟩ :=
    fj_payload_increment_first x 0 b tA wA hSA.zero hCap hLA hDataA (by rwa [hLenA])
  rw [hPA.ordinal] at hInc
  let hSB := hSA.bump hKeepB
  let hPB := hPA.bump hInc hKeepB
  have hLen := hLenB.trans hLenA
  obtain ⟨u,pc,hC,hMore,hDone,hTape⟩ :=
    fj_actual_loop_test x 0 b tB wB n m (idx+1) hPB hLB hDataB (by rwa [hLenB])
  subst u
  obtain ⟨pB,hB'⟩ := hB.silent_call
  rw [hLenA] at hB' hRB
  rw [hLen] at hC
  have hAfter := WriterCall.link (resume:=fun _ => fjCycleTest.code.initial) 0 hB' hC
  rw [silent_aligned_link] at hAfter
  have hAll := WriterCall.link (resume:=fun _ => fjCycleAfter.code.initial) 0 hA hAfter
  have hEnd : fjCycleAgain (rightPC (rightPC pc))=decide (idx+1≠fjBits n m) := by
    simp [fjCycleAgain,secondExit,rightPC,hMore]
  have hLast : fjCycleDone (rightPC (rightPC pc))=decide (idx+1=fjBits n m) := by
    simp [fjCycleDone,secondExit,rightPC,hDone]
  refine ⟨tB,wB,e+(f+(4*(128*ws.length)+3)+1)+1,rightPC (rightPC pc),?_,hEnd,hLast,hDataB,hLen,hLB,hRB,hSB,hPB⟩
  rw [fj_cycle_exit_partition]
  simpa only [List.nil_append,List.append_nil] using hAll

end P13.Diagnostics.Indexed.PhysicalAdapter
