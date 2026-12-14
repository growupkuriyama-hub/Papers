import P13.PhysicalCounting.VirtualReplayCorrect

/-! Reset the upstream machine without resetting the downstream
machine. The only input to the replay is its original read-only
tape and the downstream head ordinal in the protected bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value symbolPC)

def replayResetTail (positive : Bool) : List BankInstruction :=
  [.copy initZero (simInput false),.copy initZero (simHead false),.copy initZero (simWord false),
   .copy initZero (simStatus false),.copy initZero replayCursor.count,.copy initZero replayCursor.latch,
   .copy (simInput true) replayCursor.target] ++
    (if positive then [.dec replayCursor.target] else [])

def replayResetPlan (entry : ℕ) (positive : Bool) : List BankInstruction :=
  setBankConstant (simPC false) entry ++ replayResetTail positive

def replayResetRoutine (entry : ℕ) (positive : Bool) : AlignedRoutine :=
  alignedBankPhase (bankPlan (replayResetPlan entry positive))

def replayReset (entry : ℕ) : AlignedRoutine :=
  conditionalCall initZero [(simInput true,initZero,false)]
    (replayResetRoutine entry true) (replayResetRoutine entry false)

def replayResetEffect (entry : ℕ) (v : BankNumbers) : BankNumbers :=
  let w := Function.update v (simPC false) entry
  let w := Function.update w (simInput false) 0
  let w := Function.update w (simHead false) 0
  let w := Function.update w (simWord false) 0
  let w := Function.update w (simStatus false) 0
  let w := Function.update w replayCursor.count 0
  let w := Function.update w replayCursor.latch 0
  Function.update w replayCursor.target (v (simInput true)-1)

private theorem reset_safe_effect (entry W : ℕ) (v : BankNumbers) (h0 : v initZero=0)
    (hEntry : entry<2^W) (positive : Bool) (hp : positive=decide (v (simInput true)≠0)) :
    bankPlanSafe W (replayResetPlan entry positive) v ∧
    bankPlanEffect (replayResetPlan entry positive) v=replayResetEffect entry v := by
  rw [replayResetPlan,plan_safe_append,plan_effect_append,set_bank_constant_effect _ _ _ h0]
  refine ⟨⟨set_bank_constant_safe _ (by decide) _ _ _ h0 hEntry,?_⟩,?_⟩
  · cases positive with
    | false => simp [replayResetTail,bankPlanSafe,BankInstruction.safe]
    | true =>
      have h : 0<v (simInput true) := by
        have hh := of_decide_eq_true hp.symm
        omega
      change 0<v (69 : Fin 128) at h
      simp (disch := decide) [replayResetTail,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
        copyNumbers, h0, h,simPC,simInput,simHead,simWord,simStatus,replayCursor,simSlot]
  · cases positive with
    | false =>
      have h : v (simInput true)=0 := by
        have hh := of_decide_eq_false hp.symm
        omega
      change v (69 : Fin 128)=0 at h
      simp (disch := decide) [replayResetTail,bankPlanEffect,BankInstruction.effect,
        copyNumbers,replayResetEffect,h0,h,simPC,simInput,simHead,simWord,simStatus,replayCursor,simSlot]
    | true =>
      simp (disch := decide) [replayResetTail,bankPlanEffect,BankInstruction.effect,
        copyNumbers,replayResetEffect,h0,simPC,simInput,simHead,simWord,simStatus,replayCursor,simSlot,Function.update_idem]

theorem replay_reset_first {N b W : ℕ} (entry : ℕ) (x : Fin N→Bool)
    (t : ℕ→Symbol) (ws : List (Row 128)) (hReady : Ready b W t ws)
    (h0 : bankNumbers ws initZero=0) (hEntry : entry<2^W) :
    RunBank (replayReset entry) x 0 b W t (fun out => bankNumbers out=replayResetEffect entry (bankNumbers ws)) := by
  let plan : List (RegisterTest 128) := [(simInput true,initZero,false)]
  let positive := decide (bankNumbers ws (simInput true)≠0)
  have he : plan.all (registerTest ws)=positive := by
    change ((decide (bankNumbers ws (simInput true)=bankNumbers ws initZero))==false && true)=_
    rw [h0]
    by_cases h : bankNumbers ws (simInput true)=0 <;> simp [positive,h]
  have ⟨hSafe,hEffect⟩ := reset_safe_effect entry W (bankNumbers ws) h0 hEntry positive rfl
  obtain ⟨u,a,d,hB,hRows,hLen,hL,hR,hNums⟩ :=
    aligned_bank_phase_first (P:=fun k v => bankPlanSafe k (replayResetPlan entry positive) v)
      (F:=bankPlanEffect (replayResetPlan entry positive)) (bank_plan_first (replayResetPlan entry positive))
      x 0 b t ws hReady.2.2.1 hReady.1 hReady.rightWidth (by rwa [hReady.2.1])
  have hJob : AlignedRun (selectedRoutine (replayResetRoutine entry true) (replayResetRoutine entry false)
      (plan.all (registerTest ws))) x 0 (b+1) (b+1+128*ws.length) d t u := by
    rw [he]
    cases hp : positive <;> simpa [hp,selectedRoutine,replayResetRoutine] using hB
  have hRun := conditional_call_same_tape initZero plan _ _ x 0 b t u ws
    hReady.2.2.1 hReady.1 hReady.rightWidth hJob
  rw [hReady.2.1] at hRun hR
  exact ⟨u,a,_,hRun,⟨hRows,hLen.trans hReady.2.1,hL,hR⟩,hNums.trans hEffect⟩

def ResetKept (j : Fin 128) : Prop := TickKept j ∧ j≠replayCursor.target

private theorem replay_reset_preserves {entry : ℕ} {v : BankNumbers} {j : Fin 128} (hj : ResetKept j) :
    replayResetEffect entry v j=v j := by
  obtain ⟨⟨_,hc,hi,hj,hw,hs,hm,hl⟩,ht⟩ := hj
  simp [replayResetEffect,hc,hi,hj,hw,hs,hm,hl,ht]

structure FeederFields (N k : ℕ) (ws : List (Row 128)) : Prop where
  zero : bankNumbers ws initZero=0
  one : bankNumbers ws replayOne=1
  inputSize : bankNumbers ws (simInputBound false)=N+2
  workSize : bankNumbers ws (simWorkBound false)=k+1

private theorem replay_reset_initial {q N k : ℕ} (V : BinaryWriter q 1)
    (ws out : List (Row 128)) (h : FeederFields N k ws)
    (he : bankNumbers out=replayResetEffect V.machine.initial.val (bankNumbers ws)) :
    LiveBank (ni:=N+2) (k:=k+1) false out V.machine.initial 0 0 0 ∧
      bankNumbers out (simStatus false)=0 ∧
      replayCursor.Reads (bankNumbers out) (bankNumbers ws (simInput true)-1) .empty := by
  have keep (j : Fin 128) (hj : ResetKept j) : bankNumbers out j=bankNumbers ws j :=
    (congrFun he j).trans (replay_reset_preserves hj)
  have hZ := (keep _ ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide⟩).trans h.zero
  have hOne := (keep _ ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide⟩).trans h.one
  have hI := (keep _ ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide⟩).trans h.inputSize
  have hK := (keep _ ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide⟩).trans h.workSize
  refine ⟨⟨hZ,hOne,?_,?_,?_,?_,hI,hK⟩,?_,⟨?_,?_,?_⟩⟩ <;>
    simp (disch := decide) [he,replayResetEffect,Cursor.empty]

abbrev observedVirtualSymbol : Fin 128 := 51

def feedVirtual {q : ℕ} (V : BinaryWriter q 1) : AlignedRoutine :=
  (replayReset V.machine.initial.val).thenCall ((writerReplay V).thenCall
    (cursorSymbolCode replayCursor (simInput true) observedVirtualSymbol))

def FeederKeeps (j : Fin 128) : Prop := ResetKept j ∧ j≠observedVirtualSymbol

set_option maxHeartbeats 2000000 in
theorem feed_virtual_first {q N b W slope shift : ℕ} (V : BinaryWriter q 1) (x : Fin N→Bool)
    (t : ℕ→Symbol) (ws : List (Row 128)) (out : List Bool) (pos : Fin (out.length+2))
    (hReady : Ready b W t ws) (hMeta : FeederFields N (slope*inputBits N+shift) ws)
    (hHead : bankNumbers ws (simInput true)=pos.val)
    (hFit : slope*inputBits N+shift+1≤W) (hCapacity : replayWidth q slope shift N≤W)
    (hSize : max q 4≤2^W)
    (hSpace : ∀ as, Within V.machine x (slope*inputBits N+shift) (unboundedStart V.machine) as)
    (report : List (Fin 1))
    (hTotal : read (unboundedStep V.machine x) (unboundedStart V.machine) report=none)
    (hOutput : emission (unboundedStep V.machine x) (V.outputAt x) (unboundedStart V.machine) report=out) :
    RunBank (feedVirtual V) x 0 b W t (fun endBank =>
      bankNumbers endBank observedVirtualSymbol=(symbolPC (readInput (listInput out) pos)).val ∧
      bankNumbers endBank replayCursor.count=out.length ∧
      ∀ j,FeederKeeps j → bankNumbers endBank j=bankNumbers ws j) := by
  let entry := V.machine.initial.val
  have hInit : entry<2^W := V.machine.initial.isLt.trans_le ((le_max_left _ _).trans hSize)
  obtain ⟨ta,a,da,hA,hReadyA,hReset⟩ := replay_reset_first entry x t ws hReady hMeta.zero hInit
  obtain ⟨hBankA,hSt,hCur⟩ := replay_reset_initial V ws a hMeta hReset
  have h3 : max q 3≤2^W := le_trans (max_le_max_left _ (by decide : 3≤4)) hSize
  obtain ⟨out',cur,hUnique,hMatch,tb,mid,db,hReplay,hReadyB,_,hCursor,hPreserve⟩ :=
    total_writer_prepared_replay V x ta a (bankNumbers ws (simInput true)-1) hReadyA hBankA hSt hCur
      hFit hCapacity h3 hSpace ⟨report,hTotal⟩
  have ho : out'=out := (hUnique report hTotal).symm.trans hOutput
  subst out'
  rw [hHead] at hMatch hCursor
  have keep (j : Fin 128) (hj : ResetKept j) :
      bankNumbers mid j=bankNumbers ws j :=
    (hPreserve j hj.1).trans ((congrFun hReset j).trans (replay_reset_preserves hj))
  have hZ : bankNumbers mid initZero=0 :=
    (keep _ ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide⟩).trans hMeta.zero
  have hO : bankNumbers mid replayOne=1 :=
    (keep _ ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide⟩).trans hMeta.one
  have hPos : bankNumbers mid (simInput true)=pos.val :=
    (keep _ ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide⟩).trans hHead
  obtain ⟨u,result,dc,hR,hData,hLen,hL,hRight,hCode⟩ :=
    cursor_symbol_code_correct replayCursor (simInput true) observedVirtualSymbol x 0 b tb mid
      out pos cur hPos hCursor hMatch (by rw [hReadyB.2.1]; exact (le_max_right _ _).trans hSize)
      (by decide) hZ hO hReadyB.2.2.1 hReadyB.1 hReadyB.rightWidth
  rw [hReadyB.2.1] at hR hRight
  refine ⟨u,result,_,hA.then (hReplay.then hR),⟨hData,hLen.trans hReadyB.2.1,hL,hRight⟩,?_,?_,?_⟩
  · rw [hCode,Function.update_self]
  · rw [hCode,Function.update_of_ne (by decide : replayCursor.count≠observedVirtualSymbol),hCursor.2.1,hMatch.1]
  · intro j hj
    rw [hCode,Function.update_of_ne hj.2,keep j hj.1]

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
