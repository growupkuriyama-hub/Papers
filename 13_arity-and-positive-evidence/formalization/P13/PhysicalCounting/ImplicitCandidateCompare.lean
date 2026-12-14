import P13.PhysicalCounting.WideNextAction
import P13.PhysicalCounting.WidePackConfiguration
import P13.PhysicalCounting.ImplicitGraphRadices
import P13.PhysicalCounting.ImplicitGraphGuards

/-! Compare an instruction's computed successor to the requested
state. Only the source is unpacked. A live successor is re-encoded
and compared as an ordinal; terminal successors compare to zero or
one directly. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def localWordCols : Fin 8↪Fin 128 := ⟨![2,3,4,5,6,7,8,9],by decide⟩
def localHeadCols : Fin 6↪Fin 128 := ⟨![10,11,12,13,14,15],by decide⟩
def localPackCols : Fin 8↪Fin 128 :=
  ⟨![initZero,20,implicitRadixInput,21,implicitRadixWork,22,implicitRadixTape,23],by decide⟩
abbrev implicitCandidate : Fin 128 := 23

def candidateSelector (src : Fin 128) : GuardTree 128 Bool :=
  .node [(src,implicitTargetState,true)] (.leaf true) (.leaf false)
def candidateCompare (src : Fin 128) : AlignedRoutine :=
  (candidateSelector src).calls initZero constantGraphQuery

theorem candidate_compare_first {N : ℕ} (src : Fin 128) (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (n z : ℕ) (hA : bankNumbers ws src=n)
    (hZ : bankNumbers ws implicitTargetState=z) (h0 : bankNumbers ws initZero=0)
    (h1 : bankNumbers ws fjDivOneCol=1)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out d, AlignedRun (candidateCompare src) x i (b+1) (b+1+128*ws.length) d t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjFinalColumn=(if n=z then 1 else 0) ∧
      ∀ j,j≠fjFinalColumn→bankNumbers out j=bankNumbers ws j := by
  let f : Bool := decide (n=z)
  have hv : ∀ k,value (column k ws)=bankNumbers ws k := fun _ => rfl
  have hSel : (candidateSelector src).select ws=f := by
    simp only [candidateSelector,GuardTree.select,List.all_cons,List.all_nil,Bool.and_true,
      registerTest,hv,hA,hZ,f]
    by_cases h : n=z <;> simp [h]
  let a := if f then fjDivOneCol else initZero
  let plan : List (Fin 128×Fin 128) := [(a,fjFinalColumn)]
  obtain ⟨u,hRun,hData,hLeft,hRight⟩ := copy_routine_first initZero plan x i b t ws hL hRows hR
  have hJob : AlignedRun (constantGraphQuery ((candidateSelector src).select ws)) x i (b+1)
      (b+1+128*ws.length) (plan.length*(4*(128*ws.length)+3)) t u := by
    rw [hSel]
    exact hRun
  have hAll := GuardTree.correct_one_trace (candidateSelector src) initZero constantGraphQuery
    (fun _ => plan.length*(4*(128*ws.length)+3)) x i b t u ws hL hRows hR hJob
  refine ⟨u,runCopies plan ws,_,hAll,hData,runCopies_length _ _,hLeft,hRight,?_,?_⟩
  · rw [bankNumbers,runCopies_column]
    change bankNumbers ws a=_
    by_cases h : n=z <;> simp [a,f,h,h0,h1]
  · intro j hj
    simp [bankNumbers,runCopies_column,copyOrigin,plan,hj]

def candidateLoadTail : List BankInstruction :=
  [.copy (localHeadCols 1) (localPackCols 3),.copy (localHeadCols 3) (localPackCols 5),
   .copy (localWordCols 7) (localPackCols 7),.inc (localPackCols 7),.inc (localPackCols 7)]

def candidateLoadPlan (s : ℕ) : List BankInstruction :=
  setBankConstant (localPackCols 1) s ++ candidateLoadTail

private theorem candidate_load_safe (s W : ℕ) (v : BankNumbers) (h0 : v initZero=0)
    (hs : s<2^W) (hVal : v (localWordCols 7)+2<2^W) :
    bankPlanSafe W (candidateLoadPlan s) v := by
  rw [candidateLoadPlan,plan_safe_append,set_bank_constant_effect _ _ _ h0]
  refine ⟨set_bank_constant_safe _ (by decide) _ _ _ h0 hs,?_⟩
  have hW : v (localWordCols 7)+1<2^W := by omega
  have hW' : v (localWordCols 7)+1+1<2^W := by omega
  change v (9 : Fin 128)+1<2^W at hW
  change v (9 : Fin 128)+1+1<2^W at hW'
  simp (disch := decide) [candidateLoadTail,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
    copyNumbers,h0,hW,hW',localWordCols,localHeadCols,localPackCols]

private theorem candidate_load_frame (s : ℕ) (v : BankNumbers) (h0 : v initZero=0)
    (r : Fin 128) (hr : r≠localPackCols 1 ∧ r≠localPackCols 3 ∧ r≠localPackCols 5 ∧ r≠localPackCols 7) :
    bankPlanEffect (candidateLoadPlan s) v r=v r := by
  rw [candidateLoadPlan,plan_effect_append,set_bank_constant_effect _ _ _ h0]
  simp [candidateLoadTail,bankPlanEffect,BankInstruction.effect,copyNumbers,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2]

def activeCandidateCompare (s : ℕ) : AlignedRoutine :=
  (alignedBankPhase (bankPlan (candidateLoadPlan s))).thenCall
    ((widePackConfiguration localPackCols).thenCall (candidateCompare implicitCandidate))

def candidatePreserved (r : Fin 128) : Prop :=
  r≠localPackCols 1 ∧ r≠localPackCols 3 ∧ r≠localPackCols 5 ∧ r≠localPackCols 7 ∧ r≠fjFinalColumn

set_option maxHeartbeats 1500000 in
theorem active_candidate_compare_first {q N k : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (s : Fin q) (I : Fin (N+2)) (J : Fin (k+1))
    (w : Fin (2^(k+1))) (z : ℕ)
    (hZero : bankNumbers ws initZero=0) (hOne : bankNumbers ws fjDivOneCol=1)
    (hSourceWord : bankNumbers ws (localWordCols 7)=w.val)
    (hhI : bankNumbers ws (localHeadCols 1)=I.val) (hhJ : bankNumbers ws (localHeadCols 3)=J.val)
    (hRadI : bankNumbers ws implicitRadixInput=N+2) (hRadJ : bankNumbers ws implicitRadixWork=k+1)
    (hRadW : bankNumbers ws implicitRadixTape=2^(k+1))
    (hTgt : bankNumbers ws implicitTargetState=z) (hSize : s.val<2^ws.length)
    (hFit : (activeRank s I J w).val<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out d, AlignedRun (activeCandidateCompare s.val) x i (b+1) (b+1+128*ws.length) d t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjFinalColumn=(if (activeRank s I J w).val=z then 1 else 0) ∧
      ∀ j,candidatePreserved j → bankNumbers out j=bankNumbers ws j := by
  have hFitWord : bankNumbers ws (localWordCols 7)+2<2^ws.length := by
    rw [hSourceWord]
    rw [activeRank_value] at hFit
    omega
  obtain ⟨ta,a,da,hA,hDataA,hLenA,hLA,hRA,hNums⟩ :=
    aligned_bank_phase_first (P:=fun W v => bankPlanSafe W (candidateLoadPlan s.val) v)
      (F:=bankPlanEffect (candidateLoadPlan s.val)) (bank_plan_first (candidateLoadPlan s.val)) x i b t ws hL hRows hR
      (candidate_load_safe _ _ _ hZero hSize hFitWord)
  have hKeepA (j : Fin 128)
      (hj : j≠localPackCols 1 ∧ j≠localPackCols 3 ∧ j≠localPackCols 5 ∧ j≠localPackCols 7) :
      bankNumbers a j=bankNumbers ws j := (congrFun hNums j).trans (candidate_load_frame _ _ hZero j hj)
  have ha0 : bankNumbers a (localPackCols 0)=0 :=
    (hKeepA _ (by decide)).trans hZero
  have ha1 : bankNumbers a (localPackCols 1)=s.val := by
    rw [hNums,candidateLoadPlan,plan_effect_append,set_bank_constant_effect _ _ _ hZero]
    simp (disch := decide) [candidateLoadTail,bankPlanEffect,BankInstruction.effect,copyNumbers,localPackCols]
  have ha3 : bankNumbers a (localPackCols 3)=I.val := by
    rw [hNums,candidateLoadPlan,plan_effect_append,set_bank_constant_effect _ _ _ hZero]
    simpa (disch := decide) [candidateLoadTail,bankPlanEffect,BankInstruction.effect,copyNumbers,
      localPackCols,localHeadCols] using hhI
  have ha5 : bankNumbers a (localPackCols 5)=J.val := by
    rw [hNums,candidateLoadPlan,plan_effect_append,set_bank_constant_effect _ _ _ hZero]
    simpa (disch := decide) [candidateLoadTail,bankPlanEffect,BankInstruction.effect,copyNumbers,
      localPackCols,localHeadCols] using hhJ
  have ha7 : bankNumbers a (localPackCols 7)=w.val+2 := by
    rw [hNums,candidateLoadPlan,plan_effect_append,set_bank_constant_effect _ _ _ hZero]
    simp (disch := decide) [candidateLoadTail,bankPlanEffect,BankInstruction.effect,copyNumbers,
      localPackCols,localWordCols]
    exact hSourceWord
  obtain ⟨tb,c,db,hB,hDataB,hLenB,hLB,hRB,hRank,hKeepB⟩ :=
    wide_pack_configuration_first localPackCols x i b ta a s I J w ha0 ha1
      ((hKeepA _ (by decide)).trans hRadI) ha3 ((hKeepA _ (by decide)).trans hRadJ) ha5
      ((hKeepA _ (by decide)).trans hRadW) ha7 (by rwa [hLenA]) hLA hDataA (by rwa [hLenA])
  rw [hLenA] at hB hRB
  have hLen := hLenB.trans hLenA
  have keep (j : Fin 128)
      (hj : j≠localPackCols 1 ∧ j≠localPackCols 3 ∧ j≠localPackCols 5 ∧ j≠localPackCols 7) :
      bankNumbers c j=bankNumbers ws j :=
    (congrArg value (hKeepB j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2)).trans (hKeepA j hj)
  obtain ⟨u,out,dc,hC,hRowsC,hLenC,hLeft,hRight,hFlag,hKeepC⟩ :=
    candidate_compare_first implicitCandidate x i b tb c (activeRank s I J w).val z hRank
      ((keep _ (by decide)).trans hTgt) ((keep _ (by decide)).trans hZero)
      ((keep _ (by decide)).trans hOne) hLB hDataB (by rwa [hLen])
  rw [hLen] at hC hRight
  exact ⟨u,out,_,hA.then (hB.then hC),hRowsC,hLenC.trans hLen,hLeft,hRight,
    hFlag,fun j hj =>
      (hKeepC j hj.2.2.2.2).trans (keep j ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1⟩)⟩

end P13.Diagnostics.ReachabilityDFA
