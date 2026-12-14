import P13.PhysicalCounting.ImplicitGraphBlankBank
import P13.PhysicalCounting.StaticBankConstants
import P13.PhysicalCounting.AlignedBankPhase

/-! Actual arithmetic for the source-configuration radices. The scan
computes the bit length of N+1, not N, so the empty input receives the
correct positive exponent. Fixed coefficients are loaded by code. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

abbrev implicitSlopeReg : Fin 128 := 88
abbrev implicitExponentScratch : Fin 128 := 89

def rawLengthPlan : List BankInstruction :=
  [.copy 0 widthStateArg,.inc widthStateArg,.copy widthStateArg implicitRadixInput,.inc implicitRadixInput]

theorem raw_length_plan_safe {N W : ℕ} (v : BankNumbers) (h0 : v initZero=0)
    (hN : v 0=N) (hFit : N+2<2^W) : bankPlanSafe W rawLengthPlan v := by
  simp (disch := decide) [rawLengthPlan,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
    copyNumbers,h0,hN]
  exact ⟨by omega,hFit⟩

theorem raw_length_plan_exact {N : ℕ} (v : BankNumbers) (hN : v 0=N) :
    let f := bankPlanEffect rawLengthPlan v
    f widthStateArg=N+1 ∧ f implicitRadixInput=N+2 ∧
      ∀ j,j≠widthStateArg → j≠implicitRadixInput → f j=v j := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp (disch := decide) [rawLengthPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,hN]
  · simp (disch := decide) [rawLengthPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,hN]
  · intro j hArg hI
    simp [rawLengthPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,hArg,hI]

def implicitMetadataTail : List BankInstruction :=
  [.mulAdd implicitSlopeReg widthLo implicitRadixWork,
   .copy implicitRadixWork implicitExponentScratch,.copy initZero implicitRadixTape,.inc implicitRadixTape]

def implicitMetadataPlan (q start slope slack : ℕ) : List BankInstruction :=
  setBankConstant implicitMachineCount q ++
    (setBankConstant implicitMachineStart start ++
      (setBankConstant implicitSlopeReg slope ++
        (setBankConstant implicitRadixWork (slack+1) ++ implicitMetadataTail)))

structure ImplicitMetadataValues (q start k N : ℕ) (v : BankNumbers) : Prop where
  zero : v initZero=0
  inputRadix : v implicitRadixInput=N+2
  stateCount : v implicitMachineCount=q
  initialState : v implicitMachineStart=start
  workRadix : v implicitRadixWork=k+1
  exponent : v implicitExponentScratch=k+1
  initialPower : v implicitRadixTape=1

theorem implicit_metadata_plan {q start slope slack N W : ℕ} (v : BankNumbers)
    (hZ : v initZero=0) (hI : v implicitRadixInput=N+2) (hBits : v widthLo=inputBits N)
    (hQ : q<2^W) (hStart : start<2^W) (hOne : 1<2^W)
    (hCoeff : slope<2^W) (hFit : logarithmicCut slope slack N+1<2^W) :
    bankPlanSafe W (implicitMetadataPlan q start slope slack) v ∧
      ImplicitMetadataValues q start (logarithmicCut slope slack N) N
        (bankPlanEffect (implicitMetadataPlan q start slope slack) v) := by
  let u₁ := Function.update v implicitMachineCount q
  let u₂ := Function.update u₁ implicitMachineStart start
  let u₃ := Function.update u₂ implicitSlopeReg slope
  let u := Function.update u₃ implicitRadixWork (slack+1)
  have hu₁ : u₁ initZero=0 := hZ
  have hu₂ : u₂ initZero=0 := hZ
  have hu₃ : u₃ initZero=0 := hZ
  have hu : u initZero=0 := hZ
  have hw : u widthLo=inputBits N := hBits
  have hc : u implicitSlopeReg=slope := rfl
  have hj : u implicitRadixWork=slack+1 := rfl
  have hFit' : slack+1+slope*inputBits N<2^W := by
    unfold logarithmicCut at hFit
    omega
  have hSlack : slack+1<2^W := by omega
  have hWne : W≠0 := by intro hh; simp [hh] at hOne
  constructor
  · unfold implicitMetadataPlan
    rw [plan_safe_append,set_bank_constant_effect _ _ _ hZ]
    refine ⟨set_bank_constant_safe _ (by decide) _ _ _ hZ hQ,?_⟩
    change bankPlanSafe W (_ ++ (_ ++ (_ ++ implicitMetadataTail))) u₁
    rw [plan_safe_append,set_bank_constant_effect _ _ _ hu₁]
    refine ⟨set_bank_constant_safe _ (by decide) _ _ _ hu₁ hStart,?_⟩
    change bankPlanSafe W (_ ++ (_ ++ implicitMetadataTail)) u₂
    rw [plan_safe_append,set_bank_constant_effect _ _ _ hu₂]
    refine ⟨set_bank_constant_safe _ (by decide) _ _ _ hu₂ hCoeff,?_⟩
    change bankPlanSafe W (_ ++ implicitMetadataTail) u₃
    rw [plan_safe_append,set_bank_constant_effect _ _ _ hu₃]
    refine ⟨set_bank_constant_safe _ (by decide) _ _ _ hu₃ hSlack,?_⟩
    change bankPlanSafe W implicitMetadataTail u
    simp (disch := decide) [implicitMetadataTail,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
      copyNumbers,productNumbers,hu,hw,hc,hj,hFit',hWne]
    decide
  · unfold implicitMetadataPlan
    rw [plan_effect_append,set_bank_constant_effect _ _ _ hZ]
    change ImplicitMetadataValues q start (logarithmicCut slope slack N) N (bankPlanEffect
      (_ ++ (_ ++ (_ ++ implicitMetadataTail))) u₁)
    rw [plan_effect_append,set_bank_constant_effect _ _ _ hu₁]
    change ImplicitMetadataValues q start (logarithmicCut slope slack N) N
      (bankPlanEffect (_ ++ (_ ++ implicitMetadataTail)) u₂)
    rw [plan_effect_append,set_bank_constant_effect _ _ _ hu₂]
    change ImplicitMetadataValues q start (logarithmicCut slope slack N) N
      (bankPlanEffect (_ ++ implicitMetadataTail) u₃)
    rw [plan_effect_append,set_bank_constant_effect _ _ _ hu₃]
    change ImplicitMetadataValues q start (logarithmicCut slope slack N) N (bankPlanEffect implicitMetadataTail u)
    have hi : u implicitRadixInput=N+2 := hI
    have hq : u implicitMachineCount=q := rfl
    have hinit : u implicitMachineStart=start := rfl
    constructor <;> simp (disch := decide) [implicitMetadataTail,bankPlanEffect,BankInstruction.effect,
      copyNumbers,productNumbers,hu,hw,hc,hj,hi,hq,hinit,logarithmicCut,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

def radixPowerLayout : Fin 3↪Fin 128 := ⟨![initZero,implicitExponentScratch,implicitRadixTape],by decide⟩

theorem implicit_radix_power_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (q start k : ℕ)
    (hMeta : ImplicitMetadataValues q start k N (bankNumbers ws)) (hW : k+1<ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out, AlignedRun (powerTwo radixPowerLayout) x i (b+1) (b+1+128*ws.length)
      ((2*(k+1)+1)*(4*(128*ws.length)+3)) t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out initZero=0 ∧ bankNumbers out implicitRadixInput=N+2 ∧
      bankNumbers out implicitRadixWork=k+1 ∧ bankNumbers out implicitRadixTape=2^(k+1) ∧
      bankNumbers out implicitMachineCount=q ∧ bankNumbers out implicitMachineStart=start := by
  obtain ⟨u,out,hRun,hData,hLen,hLeft,hRight,hP,hZ,hKeep⟩ :=
    power_two_first radixPowerLayout x i b t ws (k+1) hMeta.zero hMeta.exponent hMeta.initialPower hW hL hRows hR
  have keep (j : Fin 128) (hj : j≠initZero ∧ j≠implicitExponentScratch ∧ j≠implicitRadixTape) :
      bankNumbers out j=bankNumbers ws j := by
    apply congrArg value
    apply hKeep
    rintro ⟨k,rfl⟩
    have hk : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases hk with rfl|rfl|rfl
    · exact hj.1 rfl
    · exact hj.2.1 rfl
    · exact hj.2.2 rfl
  exact ⟨u,out,hRun,hData,hLen,hLeft,hRight,(congrArg value hZ).trans hMeta.zero,
    (keep _ (by decide)).trans hMeta.inputRadix,(keep _ (by decide)).trans hMeta.workRadix,hP,
    (keep _ (by decide)).trans hMeta.stateCount,(keep _ (by decide)).trans hMeta.initialState⟩


/-- A marker-to-marker run with a fixed frame. Bank data predicates
are kept separate, so intermediate routines may have different
postconditions. -/
def GraphBankRun {N : ℕ} (A : BankPhase) (x : Fin N→Bool) (i : Fin (N+2))
    (b W : ℕ) (t u : ℕ→Symbol) : Prop :=
  ∃ as pc, FirstExit A.source x A.exit (bankAt A.source.initial i b t) as (bankAt pc i b u) ∧
    BoundedTrace A.source x (b+1+128*W) (bankAt A.source.initial i b t) as

theorem GraphBankRun.thenDo {N : ℕ} {A B : BankPhase} {x : Fin N→Bool} {i : Fin (N+2)}
    {b W : ℕ} {t u v : ℕ→Symbol}
    (hA : GraphBankRun A x i b W t u) (hB : GraphBankRun B x i b W u v) :
    GraphBankRun (A.thenDo B) x i b W t v := by
  obtain ⟨as,p,hE,hSpace⟩ := hA
  obtain ⟨bs,q,hF,hT⟩ := hB
  have hh : resumeConfig (fun (_ : Fin A.controls) => B.source.initial) (bankAt p i b u)=
      bankAt B.source.initial i b u := rfl
  have hAll := linked_first_exit A.source B.source A.exit B.exit
    (fun _ => B.source.initial) x (0 : Fin 1) hE (hh.symm ▸ hF)
  obtain ⟨hBound,_⟩ := hE.chain_bounded A.source B.source A.exit (fun _ => B.source.initial) x
    (0 : Fin 1) hSpace (hh.symm ▸ hT)
  exact ⟨as++0::bs,rightPC q,hAll,hBound⟩

def bankEnterAligned (A : AlignedRoutine) :=
  link (fixedAdvance 1) A.code advanceExit (fun _ => A.code.initial)

def alignedAtMarker (A : AlignedRoutine) : BankPhase :=
  ⟨2+A.control+2,
    link (bankEnterAligned A) (fixedRetreat 1) (secondExit A.stop) (fun _ => 0),
    secondExit (advanceExit (C:=1))⟩

theorem graph_bank_run_of_aligned {N : ℕ} {A : AlignedRoutine} {x : Fin N→Bool} {i : Fin (N+2)}
    {b W d : ℕ} {t u : ℕ→Symbol}
    (run : AlignedRun A x i (b+1) (b+1+128*W) d t u) :
    GraphBankRun (alignedAtMarker A) x i b W t u := by
  let cap := b+1+128*W
  have hCap : b+1≤cap := by dsimp [cap]; omega
  obtain ⟨p,as,_,hAS,hAE⟩ := run.trace
  obtain ⟨hGo,hGoS⟩ := fixed_advance_replay (C:=1) x i b 1 t (0 : Fin 2) (by decide)
  have hEnter : resumeConfig (fun (_ : Fin 2) => A.code.initial) (advanceAt (Fin.last 1) i (b+1) t)=
      alignedAt A.code.initial i (b+1) t := rfl
  have hE := linked_first_exit (fixedAdvance 1) A.code advanceExit A.stop
    (fun _ => A.code.initial) x (0 : Fin 1) hGo (hEnter.symm ▸ hAE)
  obtain ⟨hS,_⟩ := hGo.chain_bounded (fixedAdvance 1) A.code advanceExit (fun _ => A.code.initial)
    x (0 : Fin 1) (hGoS.mono hCap) (hEnter.symm ▸ hAS)
  obtain ⟨hBack,hBackS⟩ := fixed_retreat_first x i b 1 u (0 : Fin 2) (by decide)
  have hLeave : resumeConfig (fun (_ : Fin (2+A.control)) => (0 : Fin 2))
      (mapConfig (rightPC (q:=2)) (alignedAt p i (b+1) u))=bankAt 0 i (b+1) u := rfl
  have hAll := linked_first_exit (bankEnterAligned A) (fixedRetreat 1) (secondExit A.stop) advanceExit
    (fun _ => 0) x (0 : Fin 1) hE (hLeave.symm ▸ hBack)
  obtain ⟨hSpace,_⟩ := hE.chain_bounded (bankEnterAligned A) (fixedRetreat 1) (secondExit A.stop)
    (fun _ => 0) x (0 : Fin 1) hS (hLeave.symm ▸ hBackS.mono hCap)
  exact ⟨_,rightPC (Fin.last 1),hAll,hSpace⟩

def implicitRadices (q start slope slack : ℕ) : BankPhase :=
  (bankPlan rawLengthPlan).thenDo
    ((bitLengthPhase stateBitLength).thenDo
      ((bankPlan (implicitMetadataPlan q start slope slack)).thenDo
        (alignedAtMarker (powerTwo radixPowerLayout))))

theorem implicit_radices_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (q start slope slack : ℕ)
    (h0 : bankNumbers ws initZero=0) (hN : bankNumbers ws 0=N)
    (hQ : q<2^ws.length) (hStart : start<2^ws.length) (hSlope : slope<2^ws.length)
    (hI : N+2<2^ws.length) (hBits : inputBits N<ws.length)
    (hWork : logarithmicCut slope slack N+1<ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let k := logarithmicCut slope slack N
    ∃ u out, GraphBankRun (implicitRadices q start slope slack) x i b ws.length t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out initZero=0 ∧ bankNumbers out implicitRadixInput=N+2 ∧
      bankNumbers out implicitRadixWork=k+1 ∧ bankNumbers out implicitRadixTape=2^(k+1) ∧
      bankNumbers out implicitMachineCount=q ∧ bankNumbers out implicitMachineStart=start := by
  obtain ⟨tA,a,as,pA,hRA,hLenA,hLA,hUA,hNumA,hEA,hBA⟩ :=
    bank_plan_first rawLengthPlan x i b t ws hL hRows hR (raw_length_plan_safe _ h0 hN hI)
  have runA : GraphBankRun (bankPlan rawLengthPlan) x i b ws.length t tA := ⟨as,pA,hEA,hBA⟩
  obtain ⟨hArg,hRadix,hKeepA⟩ := raw_length_plan_exact _ hN
  have hArg' : bankNumbers a widthStateArg=N+1 := hNumA ▸ hArg
  have hRadix' : bankNumbers a implicitRadixInput=N+2 := hNumA ▸ hRadix
  have hZ' : bankNumbers a initZero=0 :=
    (congrFun hNumA _).trans ((hKeepA _ (by decide) (by decide)).trans h0)
  have hBits' : Length.width (bankNumbers a stateBitLength.arg)<a.length := by
    change Length.width (bankNumbers a widthStateArg)<a.length
    rw [hArg',hLenA]
    simpa [Length.width,inputBits] using hBits
  obtain ⟨tB,c,bs,pB,hRB,hLenB,hLB,hUB,hBitsB,hKeepB,hEB,hBB⟩ :=
    bit_length_phase_frame stateBitLength x i b tA a hLA hRA (by rwa [hLenA]) hZ' hBits'
  rw [hLenA] at hUB hBB
  have runB : GraphBankRun (bitLengthPhase stateBitLength) x i b ws.length tA tB := ⟨bs,pB,hEB,hBB⟩
  have hLenC := hLenB.trans hLenA
  have hBitsC : bankNumbers c widthLo=inputBits N := by
    change bankNumbers c widthLo=Length.width (bankNumbers a widthStateArg) at hBitsB
    rw [hArg'] at hBitsB
    simpa [Length.width,inputBits] using hBitsB
  have hZeroC := (hKeepB initZero (by decide) (by decide) (by decide)).trans hZ'
  have hRadixC := (hKeepB implicitRadixInput (by decide) (by decide) (by decide)).trans hRadix'
  have hWfit : logarithmicCut slope slack N+1<2^c.length := by
    rw [hLenC]
    exact hWork.le.trans_lt Nat.lt_two_pow_self
  obtain ⟨hSafe,hPost⟩ := implicit_metadata_plan (q:=q) (start:=start) (slope:=slope) (slack:=slack) _ hZeroC hRadixC hBitsC
    (by rwa [hLenC]) (by rwa [hLenC]) (by rw [hLenC]; omega) (by rwa [hLenC]) hWfit
  obtain ⟨tC,d,cs,pC,hRC,hLenD,hLC,hUC,hNumC,hEC,hBC⟩ :=
    bank_plan_first (implicitMetadataPlan q start slope slack) x i b tB c hLB hRB (by rwa [hLenC]) hSafe
  rw [hLenC] at hUC hBC
  have runC : GraphBankRun (bankPlan (implicitMetadataPlan q start slope slack)) x i b ws.length tB tC :=
    ⟨cs,pC,hEC,hBC⟩
  have hLenD' := hLenD.trans hLenC
  obtain ⟨u,out,hRun,hRout,hLout,hLeft,hRight,hz,hi,hj,hp,hq,hstart⟩ :=
    implicit_radix_power_first x i b tC d q start (logarithmicCut slope slack N) (hNumC.symm ▸ hPost)
      (by rwa [hLenD']) hLC hRC (by rwa [hLenD'])
  rw [hLenD'] at hRun hRight
  exact ⟨u,out,runA.thenDo (runB.thenDo (runC.thenDo (graph_bank_run_of_aligned hRun))),
    hRout,hLout.trans hLenD',hLeft,hRight,hz,hi,hj,hp,hq,hstart⟩

end P13.Diagnostics.ReachabilityDFA
