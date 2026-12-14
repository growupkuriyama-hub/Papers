import P13.PhysicalCounting.VirtualBlankBase
import P13.PhysicalCounting.VirtualBootLink

/-! A blank standard input is sufficient. The first upstream replay
computes the virtual input length, and installs the downstream
input limit without writing any virtual input symbols to tape. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.ReachabilityDFA
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)
set_option maxRecDepth 12000

def virtualLimitPlan : List BankInstruction :=
  [.copy replayCursor.count (simInputBound true),.inc (simInputBound true),.inc (simInputBound true)]

def installVirtualLimit : AlignedRoutine := alignedBankPhase (bankPlan virtualLimitPlan)

private theorem limit_plan_checked {W len : ℕ} (v : BankNumbers) (h0 : v initZero=0)
    (hLen : v replayCursor.count=len) (hF : len+2<2^W) :
    bankPlanSafe W virtualLimitPlan v ∧
      bankPlanEffect virtualLimitPlan v=Function.update v (simInputBound true) (len+2) := by
  have ha : len+1<2^W := by omega
  constructor
  · simp (disch := decide) [virtualLimitPlan,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
      copyNumbers,h0,hLen,ha,hF]
  · simp (disch := decide) [virtualLimitPlan,bankPlanEffect,BankInstruction.effect,
      copyNumbers,hLen,Function.update_idem,Nat.add_assoc]

theorem install_virtual_limit_first {N b W len : ℕ} (x : Fin N→Bool)
    (t : ℕ→Symbol) (ws : List (Row 128)) (hReady : Ready b W t ws)
    (h0 : bankNumbers ws initZero=0) (hLen : bankNumbers ws replayCursor.count=len)
    (hF : len+2<2^W) :
    RunBank installVirtualLimit x 0 b W t
      (fun out => bankNumbers out=Function.update (bankNumbers ws) (simInputBound true) (len+2)) := by
  obtain ⟨hSafe,hEffect⟩ := limit_plan_checked _ h0 hLen hF
  obtain ⟨u,out,d,hA,hRows,hL,hU,hR,hE⟩ :=
    aligned_bank_phase_first (P:=fun W v => bankPlanSafe W virtualLimitPlan v)
      (F:=bankPlanEffect virtualLimitPlan) (bank_plan_first virtualLimitPlan)
      x 0 b t ws hReady.2.2.1 hReady.1 hReady.rightWidth (by rwa [hReady.2.1])
  rw [hReady.2.1] at hA hR
  exact ⟨u,out,d,hA,⟨hRows,hL.trans hReady.2.1,hU,hR⟩,hE.trans hEffect⟩

def firstVirtualCall {p : ℕ} (A : BinaryWriter p 1) :=
  (feedVirtual A).thenCall installVirtualLimit

def frontWithAligned {q : ℕ} (R : Source q 1) (stop : Fin q→Bool) (F : AlignedRoutine) : AlignedRoutine :=
  ⟨q+F.control,link R F.code stop (fun _ => F.code.initial),secondExit F.stop⟩

def composedBoot {p q c : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c) (a s d e : ℕ) : AlignedRoutine :=
  frontWithAligned (blankVirtualBase p q a s d e B.machine.initial.val) (secondExit queryHeadsExit) (firstVirtualCall A)

private theorem link_initial_aligned {q N b W : ℕ} (R : Source q 1) (stop : Fin q→Bool)
    (F : AlignedRoutine) (x : Fin N→Bool) (t u : ℕ→Symbol) (pc : Fin q)
    {as : List (Fin 1)} (hE : FirstExit R x stop (initial R) as (alignedAt pc 0 (b+1) t))
    (hS : BoundedTrace R x (b+1+128*W) (initial R) as)
    (hF : ∃ debit, AlignedRun F x 0 (b+1) (b+1+128*W) debit t u) :
    let L := frontWithAligned R stop F
    ∃ pc as, FirstExit L.code x L.stop (initial L.code) as (alignedAt pc 0 (b+1) u) ∧
      BoundedTrace L.code x (b+1+128*W) (initial L.code) as := by
  obtain ⟨_,hF⟩ := hF
  obtain ⟨pc',bs,_,hBS,hBE⟩ := hF.trace
  let f : Fin q→Fin F.control := fun _ => F.code.initial
  have hMid : resumeConfig f (alignedAt pc (0 : Fin (N+2)) (b+1) t)=
    alignedAt F.code.initial 0 (b+1) t := rfl
  have hAll := linked_first_exit R F.code stop F.stop f x (0 : Fin 1) hE (hMid.symm ▸ hBE)
  obtain ⟨hBound,_⟩ := hE.chain_bounded R F.code stop f x (0 : Fin 1) hS (hMid.symm ▸ hBS)
  exact ⟨rightPC pc',as++0::bs,hAll,hBound⟩

private theorem keep_slot_true (j : Fin 7) :
    FeederKeeps (simSlot true j) := by
  fin_cases j <;> exact ⟨⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,
    by decide⟩,by decide⟩

set_option maxHeartbeats 2300000 in
theorem first_virtual_call_first {p q c N b a s d e : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c)
    (x : Fin N→Bool) (t : ℕ→Symbol) (ws : List (Row 128)) (out : List Bool)
    (hReady : Ready b (allocWidth p q a s d e N) t ws)
    (hBase : BaseValues p a s d e B.machine.initial.val N (bankNumbers ws))
    (hSpace : ∀ as, Within A.machine x (a*inputBits N+s) (unboundedStart A.machine) as)
    (as : List (Fin 1)) (hT : read (unboundedStep A.machine x) (unboundedStart A.machine) as=none)
    (hOut : emission (unboundedStep A.machine x) (A.outputAt x) (unboundedStart A.machine) as=out) :
    let W := allocWidth p q a s d e N
    let k := downLimit p a s d e N
    RunBank (firstVirtualCall A) x 0 b W t (fun result =>
      FeederFields N (a*inputBits N+s) result ∧
      StateBank true result (some (some (B.machine.initial,0,0,0)) : Packed q out.length k)) := by
  let W := allocWidth p q a s d e N
  let k := downLimit p a s d e N
  have hOk := allocation_ok p q a s d e N
  obtain ⟨bs,word,hY,hO,_,hLen,hUnique⟩ := deterministic_total_output A x hSpace ⟨as,hT⟩
  have hId := (hUnique as hT).symm.trans hOut
  rw [hId] at hLen
  have hLenW : out.length+2<2^W :=
    (Nat.succ_le_of_lt hLen).trans_lt (Nat.pow_lt_pow_right (by decide) hOk.replayFits)
  obtain ⟨ta,lo,da,hF,hR,_,hCount,hKeep⟩ :=
    feed_virtual_first A x t ws out 0 hReady hBase.feeder hBase.inputDown hOk.upstreamFits
      hOk.replayFits.le hOk.upstreamControlFits hSpace as hT hOut
  have h0lo : bankNumbers lo initZero=0 :=
    (hKeep _ ⟨⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide⟩,by decide⟩).trans hBase.zero
  obtain ⟨u,result,db,hSet,hFinal,hEffect⟩ :=
    install_virtual_limit_first x ta lo hR h0lo hCount hLenW
  have hKeepFin (j : Fin 128) (hj : FeederKeeps j) (hx : j≠simInputBound true) :
      bankNumbers result j=bankNumbers ws j := by rw [hEffect,Function.update_of_ne hx,hKeep j hj]
  have hMeta : FeederFields N (a*inputBits N+s) result := by
    have hm := hBase.feeder
    obtain ⟨h0,h1,hN,hK⟩ := hm
    have frame (j : Fin 128) (hH : 44≤j.val) (hc : j≠simPC false) (hi : j≠simInput false)
        (hj : j≠simHead false) (hw : j≠simWord false) (hs : j≠simStatus false)
        (hx : j≠replayCursor.count) (hy : j≠replayCursor.latch) (ht : j≠replayCursor.target)
        (ho : j≠observedVirtualSymbol) (hr : j≠simInputBound true) :=
      hKeepFin j ⟨⟨⟨hH,hc,hi,hj,hw,hs,hx,hy⟩,ht⟩,ho⟩ hr
    exact ⟨(frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0,
      (frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1,
      (frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN,
      (frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hK⟩
  have same (j : Fin 7) (hj : j≠4) :
      bankNumbers result (simSlot true j)=bankNumbers ws (simSlot true j) :=
    hKeepFin _ (keep_slot_true j) ((by decide : ∀ j : Fin 7,j≠4 → simSlot true j ≠ simInputBound true) j hj)
  have hBound : bankNumbers result (simInputBound true)=out.length+2 := by rw [hEffect,Function.update_self]
  exact ⟨u,result,_,hF.then hSet,hFinal,hMeta,
    (same 6 (by decide)).trans hBase.live,
    ⟨hMeta.zero,hMeta.one,(same 0 (by decide)).trans hBase.initial,
      (same 1 (by decide)).trans hBase.inputDown,(same 2 (by decide)).trans hBase.workHead,
      (same 3 (by decide)).trans hBase.workWord,hBound,(same 5 (by decide)).trans hBase.workDown⟩⟩

set_option maxHeartbeats 1800000 in
theorem composed_boot_first {p q c N : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c) (a s d e : ℕ)
    (x : Fin N→Bool) (out : List Bool)
    (hSpace : ∀ as, Within A.machine x (a*inputBits N+s) (unboundedStart A.machine) as)
    (rep : List (Fin 1)) (hT : read (unboundedStep A.machine x) (unboundedStart A.machine) rep=none)
    (hOut : emission (unboundedStep A.machine x) (A.outputAt x) (unboundedStart A.machine) rep=out) :
    let M := composedBoot A B a s d e
    let W := allocWidth p q a s d e N
    let b := diagnosticOrigin
    let k := downLimit p a s d e N
    ∃ u ws pc as,
      FirstExit M.code x M.stop (initial M.code) as (alignedAt pc 0 (b+1) u) ∧
      BoundedTrace M.code x (b+1+128*W) (initial M.code) as ∧
      Ready b W u ws ∧ FeederFields N (a*inputBits N+s) ws ∧
      StateBank true ws (some (some (B.machine.initial,0,0,0)) : Packed q out.length k) := by
  let b := diagnosticOrigin
  let W := allocWidth p q a s d e N
  let R := blankVirtualBase p q a s d e B.machine.initial.val
  let F := firstVirtualCall A
  obtain ⟨t,lo,⟨as,hA,hS⟩,hR,hBase⟩ :=
    blank_virtual_base_first x p q a s d e B.machine.initial.val B.machine.initial.isLt
  obtain ⟨u,ws,d',hF,hFinal,hFields,hStart⟩ :=
    first_virtual_call_first A B x t lo out hR hBase hSpace rep hT hOut
  have hLeft : ∃ r, FirstExit R x (secondExit queryHeadsExit) (initial R) as
      (alignedAt r (0 : Fin (N+2)) (b+1) t) := ⟨rightPC (rightPC (Fin.last 1)),hA⟩
  obtain ⟨r,hLeft⟩ := hLeft
  obtain ⟨pc,trace,hExit,hAll⟩ :=
    link_initial_aligned R (secondExit queryHeadsExit) F x t u r (b:=b) (W:=W) hLeft hS ⟨d',hF⟩
  exact ⟨u,ws,pc,trace,hExit,hAll,hFinal,hFields,hStart⟩

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
