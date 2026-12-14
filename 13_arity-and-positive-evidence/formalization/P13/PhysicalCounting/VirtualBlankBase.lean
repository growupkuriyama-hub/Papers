import P13.PhysicalCounting.VirtualAllocator

/-! Actual blank-start allocation and the two input-independent
machine frames. The downstream input limit is filled by one
verified replay, after this boot. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.ReachabilityDFA
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def baseCopies : List BankInstruction :=
  [.copy implicitRadixInput (simInputBound false),.copy initZero (simInput true),
   .copy initZero (simHead true),.copy initZero (simWord true),.copy initZero (simStatus true)]

def basePlan (p a s d e start : ℕ) : List BankInstruction :=
  affinePlan (simWorkBound false) a (s+1) ++
  (affinePlan (simWorkBound true) (downScale a d) (downShift p s d e+1) ++
   (setBankConstant (simPC true) start ++ (setBankConstant replayOne 1 ++ baseCopies)))

structure BaseValues (p a s d e start N : ℕ) (v : BankNumbers) : Prop where
  zero : v initZero=0
  one : v replayOne=1
  inputUp : v (simInputBound false)=N+2
  workUp : v (simWorkBound false)=a*inputBits N+s+1
  workDown : v (simWorkBound true)=downLimit p a s d e N+1
  initial : v (simPC true)=start
  inputDown : v (simInput true)=0
  workHead : v (simHead true)=0
  workWord : v (simWord true)=0
  live : v (simStatus true)=0

theorem BaseValues.feeder {p a s d e start N : ℕ} {ws : List (Row 128)}
    (h : BaseValues p a s d e start N (bankNumbers ws)) :
    FeederFields N (a*inputBits N+s) ws := ⟨h.zero,h.one,h.inputUp,h.workUp⟩

private theorem base_plan_checked {p a s d e start N W : ℕ} (v : BankNumbers)
    (hZ : v initZero=0) (hI : v implicitRadixInput=N+2) (hB : v widthLo=inputBits N)
    (hA : a<2^W) (hD : downScale a d<2^W) (hStart : start<2^W) (h1 : 1<2^W)
    (hUp : a*inputBits N+s+1<2^W) (hDown : downLimit p a s d e N+1<2^W) :
    bankPlanSafe W (basePlan p a s d e start) v ∧ BaseValues p a s d e start N
      (bankPlanEffect (basePlan p a s d e start) v) := by
  let x := (s+1)+a*v widthLo
  let u := Function.update (Function.update (Function.update v coefficientCell a) (simWorkBound false) x) productScratch 0
  have hu : u initZero=0 := by simpa (disch := decide) [u] using hZ
  have hBu : u widthLo=inputBits N := by simpa (disch := decide) [u] using hB
  let y := downShift p s d e+1+downScale a d*u widthLo
  let v' := Function.update (Function.update (Function.update u coefficientCell (downScale a d)) (simWorkBound true) y) productScratch 0
  have hv : v' initZero=0 := by simpa (disch := decide) [v'] using hu
  let w := Function.update v' (simPC true) start
  have hw : w initZero=0 := by simpa (disch := decide) [w] using hv
  let z := Function.update w replayOne 1
  have hx : x=a*inputBits N+s+1 := by rw [show x=s+1+a*v widthLo from rfl,hB]; omega
  have hy : y=downLimit p a s d e N+1 := by rw [show y=downShift p s d e+1+downScale a d*u widthLo from rfl,hBu]; unfold downLimit; omega
  obtain ⟨hSafe1,hPost1⟩ := affine_plan (simWorkBound false) a (s+1) v hZ
    (by decide) (by decide) (by decide) (by decide) hA (by change x<_; rwa [hx])
  obtain ⟨hSafe2,hPost2⟩ := affine_plan (simWorkBound true) (downScale a d) (downShift p s d e+1) u hu
    (by decide) (by decide) (by decide) (by decide) hD (by change y<_; rwa [hy])
  unfold basePlan
  rw [plan_safe_append,plan_effect_append,hPost1]
  change (_ ∧ bankPlanSafe W (_ ++ _) u) ∧ BaseValues p a s d e start N (bankPlanEffect (_ ++ _) u)
  rw [plan_safe_append,plan_effect_append,hPost2]
  change (_ ∧ _ ∧ bankPlanSafe W (_ ++ _) v') ∧ BaseValues p a s d e start N (bankPlanEffect (_ ++ _) v')
  rw [plan_safe_append,plan_effect_append,set_bank_constant_effect _ _ _ hv]
  change (_ ∧ _ ∧ _ ∧ bankPlanSafe W (_ ++ _) w) ∧ BaseValues p a s d e start N (bankPlanEffect (_ ++ _) w)
  rw [plan_safe_append,plan_effect_append,set_bank_constant_effect _ _ _ hw]
  refine ⟨⟨hSafe1,hSafe2,set_bank_constant_safe _ (by decide) _ _ _ hv hStart,
    set_bank_constant_safe _ (by decide) _ _ _ hw h1,?_⟩,?_⟩
  · exact ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩
  · change BaseValues p a s d e start N (bankPlanEffect baseCopies z)
    have h0 : z initZero=0 := hw
    have hO : z replayOne=1 := rfl
    have hi : z implicitRadixInput=N+2 := by simpa (disch := decide) [z,w,v',u] using hI
    have hk : z (simWorkBound false)=x := by simp (disch := decide) [z,w,v',u]
    have hkd : z (simWorkBound true)=y := by simp (disch := decide) [z,w,v']
    have hSt : z (simPC true)=start := by simp (disch := decide) [z,w]
    constructor <;>
      simp (disch := decide) [baseCopies,bankPlanEffect,BankInstruction.effect,copyNumbers,h0,hO,hi,hk,hkd,hSt,hx,hy]

def virtualBootPhase (p a s d e start : ℕ) : BankPhase :=
  (bankPlan rawLengthPlan).thenDo ((bitLengthPhase stateBitLength).thenDo (bankPlan (basePlan p a s d e start)))

def blankVirtualBase (p q a s d e start : ℕ) :=
  graphBoot (blankWorkspace (allocExtra p q a s d e) (allocPad a d))
    (blankWorkspaceExit (allocExtra p q a s d e) (allocPad a d)) (virtualBootPhase p a s d e start)

set_option maxHeartbeats 2300000 in
theorem blank_virtual_base_first {N : ℕ} (x : Fin N→Bool) (p q a s d e start : ℕ) (hStart : start<q) :
    let W := allocWidth p q a s d e N
    let R := blankWorkspace (allocExtra p q a s d e) (allocPad a d)
    let stop := blankWorkspaceExit (allocExtra p q a s d e) (allocPad a d)
    ∃ u ws, GraphBootTrace R stop (virtualBootPhase p a s d e start) x diagnosticOrigin W u ∧
      Ready diagnosticOrigin W u ws ∧ BaseValues p a s d e start N (bankNumbers ws) := by
  let W := allocWidth p q a s d e N
  let b := diagnosticOrigin
  let i : Fin (N+2) := ⟨N+1,by omega⟩
  let extra := allocExtra p q a s d e
  let pad := allocPad a d
  have hExtra : 0<extra := by unfold extra allocExtra allocScale; omega
  obtain ⟨t,ws,as,hLen,hRows,hL,hR,hBank,hExit,hBound⟩ := blank_workspace_first x extra pad hExtra
  change ws.length=W at hLen
  have hOk := allocation_ok p q a s d e N
  have hRight : t (b+1+128*ws.length)=marker := by rw [hLen]; exact hR
  have h0 : bankNumbers ws initZero=0 := hBank initZero
  have hN : bankNumbers ws 0=N := hBank 0
  obtain ⟨ta,lo,bs,pcA,hRowsA,hLenA,hLA,hRA,hNumA,hEA,hSA⟩ :=
    bank_plan_first rawLengthPlan x i b t ws hL hRows hRight
      (raw_length_plan_safe _ h0 hN (by rw [hLen]; exact hOk.originalRadixFits))
  obtain ⟨hArg,hRadix,hKeep⟩ := raw_length_plan_exact _ hN
  have hArgA := (congrFun hNumA widthStateArg).trans hArg
  have hRadixA := (congrFun hNumA implicitRadixInput).trans hRadix
  have hZA := (congrFun hNumA initZero).trans ((hKeep _ (by decide) (by decide)).trans h0)
  have hWidth : Length.width (bankNumbers lo stateBitLength.arg)<lo.length := by
    change Length.width (bankNumbers lo widthStateArg)<lo.length
    rw [hArgA,hLenA,hLen]
    simpa [Length.width,inputBits] using hOk.inputBitsFit
  obtain ⟨tb,mid,cs,pcB,hRowsB,hLenB,hLB,hRB,hBits,hKeepB,hEB,hSB⟩ :=
    bit_length_phase_frame stateBitLength x i b ta lo hLA hRowsA (by rwa [hLenA]) hZA hWidth
  have hLenMid : mid.length=W := hLenB.trans (hLenA.trans hLen)
  have hBitsB : bankNumbers mid widthLo=inputBits N := by
    change bankNumbers mid widthLo=Length.width (bankNumbers lo widthStateArg) at hBits
    rw [hArgA] at hBits
    simpa [Length.width,inputBits] using hBits
  have hZB := (hKeepB initZero (by decide) (by decide) (by decide)).trans hZA
  have hRadixB := (hKeepB implicitRadixInput (by decide) (by decide) (by decide)).trans hRadixA
  have hUp := hOk.upstreamFits.trans_lt (Nat.lt_two_pow_self (n:=W))
  have hDown := hOk.downstreamFits.trans_lt (Nat.lt_two_pow_self (n:=W))
  have hStart' := hStart.trans_le ((le_max_left q 3).trans hOk.downstreamControlFits)
  have hOne := (by decide : 1<4).trans_le ((le_max_right p 4).trans hOk.upstreamControlFits)
  obtain ⟨hSafe,hPost⟩ := base_plan_checked (p:=p) (a:=a) (s:=s) (d:=d) (e:=e) (start:=start)
    _ hZB hRadixB hBitsB ((le_max_left _ _).trans_lt hOk.fixedSlopesFit)
    ((le_max_right _ _).trans_lt hOk.fixedSlopesFit) hStart' hOne hUp hDown
  obtain ⟨u,out,ds,pcC,hData,hLenC,hLeft,hRightC,hNum,hEC,hSC⟩ :=
    bank_plan_first (basePlan p a s d e start) x i b tb mid hLB hRowsB (by rwa [hLenB])
      (by rwa [hLenMid])
  have hLenA' := hLenA.trans hLen
  rw [hLen] at hSA
  rw [hLenA'] at hSB
  rw [hLenMid] at hSC hRightC
  have ha : GraphBankRun (bankPlan rawLengthPlan) x i b W t ta := ⟨bs,pcA,hEA,hSA⟩
  have hb : GraphBankRun (bitLengthPhase stateBitLength) x i b W ta tb := ⟨cs,pcB,hEB,hSB⟩
  have hc : GraphBankRun (bankPlan (basePlan p a s d e start)) x i b W tb u := ⟨ds,pcC,hEC,hSC⟩
  exact ⟨u,out,graph_boot_trace _ _ _ x i b W t u _ as hExit hBound (ha.thenDo (hb.thenDo hc)),
    ⟨hData,hLenC.trans hLenMid,hLeft,hRightC⟩,hNum.symm ▸ hPost⟩

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
