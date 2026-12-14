import P13.PhysicalCounting.ImplicitLocalObserve
import P13.PhysicalCounting.WidePackedConfiguration

/-! The physical nonterminal-source record test begins with a packed
source ordinal and protected target ordinal. It unpacks the original
source register values, then uses the real control, original input
and work-bit observations to select the finite local command batch. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

abbrev activeUnpackTwo : Fin 128 := 28
abbrev activeUnpackScratch : Fin 128 := 31

def activeUnpackCols : Fin 10↪Fin 128 :=
  ⟨![fjDivOneCol,activeUnpackTwo,savedLocalWord,implicitRadixTape,implicitRadixWork,
     implicitRadixInput,savedLocalWork,savedLocalInput,savedLocalControl,activeUnpackScratch],by decide⟩

def activeUnpackCopies : List BankInstruction :=
  [.copy implicitSourceState savedLocalWord,.copy initZero savedLocalWork,
   .copy initZero savedLocalInput,.copy initZero savedLocalControl]

def activeUnpackPlan := setBankConstant activeUnpackTwo 2 ++ activeUnpackCopies

def activeUnpack : AlignedRoutine :=
  (alignedBankPhase (bankPlan activeUnpackPlan)).thenCall (widePackedActive activeUnpackCols)

def activeRecordCompare {q c : ℕ} (M : Program q c) (hq : 0<q) : AlignedRoutine :=
  activeUnpack.thenCall (observedControlChoice M hq)

structure ActiveQueryInput (ws : List (Row 128)) (q N k p z : ℕ) : Prop where
  zero : bankNumbers ws initZero=0
  one : bankNumbers ws fjDivOneCol=1
  inputRadix : bankNumbers ws implicitRadixInput=N+2
  workRadix : bankNumbers ws implicitRadixWork=k+1
  tapeRadix : bankNumbers ws implicitRadixTape=2^(k+1)
  configurationCount : bankNumbers ws implicitStateCount=P11.Complexity.WorkTape.size q N k
  source : bankNumbers ws implicitSourceState=p
  target : bankNumbers ws implicitTargetState=z

set_option maxHeartbeats 1600000 in
theorem active_unpack_first {q N k : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (s : Fin q) (I : Fin (N+2)) (J : Fin (k+1))
    (w : Fin (2^(k+1))) (z : ℕ)
    (hIn : ActiveQueryInput ws q N k (activeRank s I J w).val z)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out d, AlignedRun activeUnpack x i (b+1) (b+1+128*ws.length) d t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      OriginalActiveBank out s I J w z ∧ bankNumbers out savedLocalControl=s.val ∧ LocalCallerFrame ws out := by
  have hFit : 2<2^ws.length := by
    have h := column_value_fits implicitSourceState ws
    change bankNumbers ws implicitSourceState<2^ws.length at h
    rw [hIn.source,activeRank_value] at h
    omega
  have hSafe : bankPlanSafe ws.length activeUnpackPlan (bankNumbers ws) := by
    rw [activeUnpackPlan,plan_safe_append]
    refine ⟨set_bank_constant_safe _ (by decide) _ _ _ hIn.zero hFit,?_⟩
    simp [activeUnpackCopies,bankPlanSafe,BankInstruction.safe]
  obtain ⟨tA,a,da,hA,hDataA,hLenA,hLA,hRA,hNumbers⟩ :=
    aligned_bank_phase_first (P:=fun W v => bankPlanSafe W activeUnpackPlan v)
      (F:=bankPlanEffect activeUnpackPlan) (bank_plan_first activeUnpackPlan) x i b t ws hL hRows hR hSafe
  rw [activeUnpackPlan,plan_effect_append,set_bank_constant_effect _ _ _ hIn.zero] at hNumbers
  have val₁ : bankNumbers a activeUnpackTwo=2 := by
    simp (disch := decide) [hNumbers,activeUnpackCopies,bankPlanEffect,BankInstruction.effect,copyNumbers]
  have val₂ : bankNumbers a savedLocalWord=(activeRank s I J w).val := by
    simpa (disch := decide) [hNumbers,activeUnpackCopies,bankPlanEffect,BankInstruction.effect,copyNumbers] using hIn.source
  have valKeep (j : Fin 128) (h : j≠activeUnpackTwo ∧ j≠savedLocalWord ∧ j≠savedLocalWork ∧
      j≠savedLocalInput ∧ j≠savedLocalControl) : bankNumbers a j=bankNumbers ws j := by
    simp [hNumbers,activeUnpackCopies,bankPlanEffect,BankInstruction.effect,copyNumbers,h.1,h.2.1,
      h.2.2.1,h.2.2.2.1,h.2.2.2.2]
  have hP (j : Fin 10) (h9 : j≠9) (h2 : j≠2) :
      value (column (activeUnpackCols j) a)=packedRankBank 0 N k j := by
    have hh : j=0 ∨ j=1 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (valKeep _ (by decide)).trans hIn.one
    · exact val₁
    · exact (valKeep _ (by decide)).trans hIn.tapeRadix
    · exact (valKeep _ (by decide)).trans hIn.workRadix
    · exact (valKeep _ (by decide)).trans hIn.inputRadix
    · change bankNumbers a savedLocalWork=0
      simp (disch := decide) [hNumbers,activeUnpackCopies,bankPlanEffect,BankInstruction.effect,copyNumbers,hIn.zero]
    · change bankNumbers a savedLocalInput=0
      simp (disch := decide) [hNumbers,activeUnpackCopies,bankPlanEffect,BankInstruction.effect,copyNumbers,hIn.zero]
    · change bankNumbers a savedLocalControl=0
      simp (disch := decide) [hNumbers,activeUnpackCopies,bankPlanEffect,BankInstruction.effect,copyNumbers,hIn.zero]
  obtain ⟨u,out,d,hB,hData,hLen,hLeft,hRight,hWord,hWork,hInput,hControl,hKeep⟩ :=
    wide_packed_active_first activeUnpackCols x i b tA a s I J w val₁ val₂ hP hLA hDataA (by rwa [hLenA])
  rw [hLenA] at hB hRight
  have keep (j : Fin 128)
      (h : j≠activeUnpackTwo ∧ j≠savedLocalWord ∧ j≠savedLocalWork ∧ j≠savedLocalInput ∧
        j≠savedLocalControl ∧ j≠activeUnpackScratch) : bankNumbers out j=bankNumbers ws j :=
    (congrArg value (hKeep j h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)).trans
      (valKeep j ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩)
  refine ⟨u,out,_,hA.then hB,hData,hLen.trans hLenA,hLeft,hRight,
    ⟨hInput,hWork,hWord,(keep _ (by decide)).trans hIn.zero,(keep _ (by decide)).trans hIn.one,
      (keep _ (by decide)).trans hIn.inputRadix,(keep _ (by decide)).trans hIn.workRadix,
      (keep _ (by decide)).trans hIn.tapeRadix,(keep _ (by decide)).trans hIn.configurationCount,
      (keep _ (by decide)).trans hIn.target⟩,hControl,?_⟩
  intro j hj _
  have hi (a : Fin 128) (ha : a.val<44) : j≠a := by
    intro e
    rw [e] at hj
    omega
  exact keep j ⟨hi _ (by decide),hi _ (by decide),hi _ (by decide),
    hi _ (by decide),hi _ (by decide),hi _ (by decide)⟩

theorem active_record_compare_first {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool)
    (hq : 0<q) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (s : Fin q) (I : Fin (N+2)) (J : Fin (k+1)) (w : Fin (2^(k+1)))
    (z : Fin (P11.Complexity.WorkTape.size q N k))
    (hIn : ActiveQueryInput ws q N k (activeRank s I J w).val z.val)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    FixedChoicePost (activeRecordCompare M hq) x 0 b t ws
      (fun ys => OriginalActiveBank ys s I J w z.val ∧ LocalCallerFrame ws ys) (packedArcBit M x (activeRank s I J w) z) := by
  obtain ⟨tA,a,d,hA,hDataA,hLenA,hLA,hRA,hOrig,hControl,hFrame⟩ :=
    active_unpack_first x 0 b t ws s I J w z.val hIn hL hRows hR
  obtain ⟨u,out,db,hB,hData,hLen,hLeft,hRight,hVal,hOut⟩ :=
    observed_control_choice_first M x hq b tA a s I J w z hOrig hControl hLA hDataA (by rwa [hLenA])
  rw [hLenA] at hB hRight
  refine ⟨u,out,_,hA.then hB,hData,hLen.trans hLenA,hLeft,hRight,hVal,⟨hOut.1,hFrame.trans hOut.2⟩⟩

end P13.Diagnostics.ReachabilityDFA
