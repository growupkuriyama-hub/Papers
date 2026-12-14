import P13.PhysicalCounting.ReachabilityGraphPayload
import P13.PhysicalCounting.FleischerJackPayloadLoop

/-! A single progress ordinal, actual increment, and a no-output
guard. The transition and final loops differ only in their end
register, and together cover every output payload position once. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)
open DiagnosticColumns
set_option maxRecDepth 4096

def graphLoopStop (mode : DfaRecord) (n : ℕ) : ℕ :=
  match mode with
  | .transition => graphDfaCells n
  | .finalFlag => graphDfaBits n
def graphLoopStart (mode : DfaRecord) (n : ℕ) : ℕ :=
  match mode with
  | .transition => 0
  | .finalFlag => graphDfaCells n
def graphEndReg (mode : DfaRecord) : Fin 128 :=
  match mode with
  | .transition => graphTransitionCount
  | .finalFlag => fjPayloadCount

theorem graph_index_range (mode : DfaRecord) (n idx : ℕ) :
    GraphIndexIn mode n idx ↔ graphLoopStart mode n ≤ idx ∧ idx<graphLoopStop mode n := by
  cases mode <;> simp [GraphIndexIn,graphLoopStart,graphLoopStop]

theorem graph_end_reg {ws : List (Row 128)} {n s idx : ℕ} (mode : DfaRecord)
    (h : GraphPayloadBank ws n s idx) : bankNumbers ws (graphEndReg mode)=graphLoopStop mode n := by
  cases mode
  · exact h.payloadCount
  · exact h.transitionCount

def graphCycleGuard (mode : DfaRecord) : List (RegisterTest 128) :=
  [(fjOutputOrdinal,graphEndReg mode,false)]
def graphCycleTest (mode : DfaRecord) := guardRoutine initZero (graphCycleGuard mode)
def graphCycleAfter (mode : DfaRecord) :=
  linkWriter fjBumpAligned.silentWriter (graphCycleTest mode).silentWriter
    fjBumpAligned.stop (fun _ => (graphCycleTest mode).code.initial)
def graphCycleAfterExit (mode : DfaRecord) :
    Fin (virtualControls (graphCycleAfter mode).machine)→Bool :=
  secondExit (graphCycleTest mode).stop
def graphPayloadCycle (mode : DfaRecord) :=
  linkWriter (graphOrdinalBitWriter mode) (graphCycleAfter mode)
    (graphOrdinalBitExit mode) (fun _ => (graphCycleAfter mode).machine.initial)
def graphMoreTag (mode : DfaRecord) (k : Fin (graphCycleTest mode).control) : Bool :=
  (graphCycleTest mode).stop k && guardTag (graphCycleGuard mode) k
def graphDoneTag (mode : DfaRecord) (k : Fin (graphCycleTest mode).control) : Bool :=
  (graphCycleTest mode).stop k && !guardTag (graphCycleGuard mode) k
def graphCycleAgain (mode : DfaRecord) :
    Fin (virtualControls (graphPayloadCycle mode).machine)→Bool :=
  secondExit (secondExit (graphMoreTag mode))
def graphCycleDone (mode : DfaRecord) :
    Fin (virtualControls (graphPayloadCycle mode).machine)→Bool :=
  secondExit (secondExit (graphDoneTag mode))
def graphPayloadLoop (mode : DfaRecord) := loopWriter (graphPayloadCycle mode) (graphCycleAgain mode)

private theorem second_exit_or {q r : ℕ} (f g : Fin r→Bool) (p : Fin (q+r)) :
    (secondExit f p || secondExit g p) = secondExit (fun j => f j || g j) p := by
  unfold secondExit
  cases finSumFinEquiv.symm p <;> rfl

theorem graph_cycle_exit_partition (mode : DfaRecord) :
    (fun p => graphCycleAgain mode p || graphCycleDone mode p) = secondExit (graphCycleAfterExit mode) := by
  have hLeaf : (fun p => graphMoreTag mode p || graphDoneTag mode p)=(graphCycleTest mode).stop := by
    funext p
    unfold graphMoreTag graphDoneTag
    cases (graphCycleTest mode).stop p <;> cases guardTag (graphCycleGuard mode) p <;> rfl
  funext p
  change (secondExit (secondExit (graphMoreTag mode)) p || secondExit (secondExit (graphDoneTag mode)) p)=
    secondExit (secondExit (graphCycleTest mode).stop) p
  rw [second_exit_or]
  have hM : (fun k : Fin (virtualControls (graphCycleAfter mode).machine) =>
      secondExit (graphMoreTag mode) k || secondExit (graphDoneTag mode) k)=
      secondExit (graphCycleTest mode).stop := by
    funext k
    rw [second_exit_or,hLeaf]
  exact congrArg (fun g : Fin (virtualControls (graphCycleAfter mode).machine)→Bool =>
    secondExit (q:=virtualControls (graphOrdinalBitWriter mode).machine) g p) hM

theorem GraphPayloadBank.bump {ws ys : List (Row 128)} {n s idx : ℕ}
    (h : GraphPayloadBank ws n s idx) (hNext : bankNumbers ys fjOutputOrdinal=idx+1)
    (hKeep : ∀ k,k≠fjOutputOrdinal → bankNumbers ys k=bankNumbers ws k) :
    GraphPayloadBank ys n s (idx+1) :=
  ⟨(hKeep _ (by decide)).trans h.stateCount,(hKeep _ (by decide)).trans h.alphabetCount,
   (hKeep _ (by decide)).trans h.inputWidth,(hKeep _ (by decide)).trans h.startState,
   (hKeep _ (by decide)).trans h.zero,(hKeep _ (by decide)).trans h.one,
   (hKeep _ (by decide)).trans h.outputStates,(hKeep _ (by decide)).trans h.outputLabels,
   (hKeep _ (by decide)).trans h.outputWidth,(hKeep _ (by decide)).trans h.rowStride,
   (hKeep _ (by decide)).trans h.transitionCount,(hKeep _ (by decide)).trans h.payloadCount,hNext⟩

theorem graph_loop_guard_first {N : ℕ} (mode : DfaRecord) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (n s idx : ℕ) (h : GraphPayloadBank ws n s idx)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ pc, WriterCall (graphCycleTest mode).silentWriter x (graphCycleTest mode).stop (b+1+128*ws.length)
        (4*(128*ws.length)+3) (alignedAt (graphCycleTest mode).code.initial i (b+1) t)
        (alignedAt pc i (b+1) t) [] ∧
      graphMoreTag mode pc=decide (idx≠graphLoopStop mode n) ∧
      graphDoneTag mode pc=decide (idx=graphLoopStop mode n) := by
  let plan := graphCycleGuard mode
  let D := guardDriver initZero plan
  let g := guardReturn plan (plan.all (registerTest ws))
  let pc := drivePC g ((D.cmd g).macro (c:=1)).initial
  obtain ⟨as,u,hTime,hB,hE,hData,hFrame⟩ := guard_first initZero plan x i b t ws hL hRows hR
  have hT : u=t := guard_unchanged_tape hRows hData hFrame
  subst u
  have hS : (graphCycleTest mode).stop pc=true := hE.at_end
  have hV : ∀ k,value (column k ws)=bankNumbers ws k := fun _ => rfl
  have hG : guardTag plan pc=decide (idx≠graphLoopStop mode n) := by
    rw [guard_tag_exact plan]
    simp [plan,graphCycleGuard,registerTest,hV,h.ordinal,graph_end_reg mode h]
  have hSilent : emission (TwoTrack.step (graphCycleTest mode).silentWriter.machine x)
      ((graphCycleTest mode).silentWriter.outputAt x) (alignedAt (graphCycleTest mode).code.initial i (b+1) t)
      as=[] := silent_emission (graphCycleTest mode).silentWriter x _ as (fun _ _ _ _ => rfl)
  refine ⟨pc,⟨⟨as,?_,hE,hB,hSilent⟩⟩,?_,?_⟩
  · simpa [plan,graphCycleGuard] using hTime
  · unfold graphMoreTag
    rw [hS,show guardTag (graphCycleGuard mode) pc=decide (idx≠graphLoopStop mode n) from hG]
    rfl
  · unfold graphDoneTag
    rw [hS,show guardTag (graphCycleGuard mode) pc=decide (idx≠graphLoopStop mode n) from hG]
    by_cases h : idx=graphLoopStop mode n <;> simp [h]


/-- The post-emission increment and stopping test form one physical
no-output call with no layout change. -/
theorem graph_after_first {N : ℕ} (mode : DfaRecord) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (n s idx : ℕ)
    (hBank : GraphPayloadBank ws n s idx) (hIdx : idx<graphLoopStop mode n)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out pc debit,
      WriterCall (graphCycleAfter mode) x (graphCycleAfterExit mode) (b+1+128*ws.length)
        debit (alignedAt (graphCycleAfter mode).machine.initial i (b+1) t) (alignedAt (rightPC pc) i (b+1) u) [] ∧
      graphMoreTag mode pc=decide (idx+1≠graphLoopStop mode n) ∧
      graphDoneTag mode pc=decide (idx+1=graphLoopStop mode n) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      GraphPayloadBank out n s (idx+1) := by
  have hCap : bankNumbers ws fjOutputOrdinal+1<2^ws.length := by
    rw [hBank.ordinal]
    have hb : bankNumbers ws (graphEndReg mode)<2^ws.length := column_value_fits (graphEndReg mode) ws
    rw [graph_end_reg mode hBank] at hb
    exact (Nat.succ_le_of_lt hIdx).trans_lt hb
  obtain ⟨u,out,d,hInc,hData,hLen,hU,hV,hn,hKeep⟩ :=
    fj_payload_increment_first x i b t ws hBank.zero hCap hL hRows hR
  rw [hBank.ordinal] at hn
  have hNext := hBank.bump hn hKeep
  obtain ⟨pc,hGuard,hMore,hDone⟩ := graph_loop_guard_first mode x i b u out n s (idx+1)
    hNext hU hData (by rwa [hLen])
  rw [hLen] at hGuard
  obtain ⟨_, hSilent⟩ := hInc.silent_call
  have hAfter := WriterCall.link (resume:=fun _ => (graphCycleTest mode).code.initial) 0 hSilent hGuard
  exact ⟨u,out,pc,_,hAfter,hMore,hDone,hData,hLen,hU,hV,hNext⟩

end P13.Diagnostics.ReachabilityDFA
