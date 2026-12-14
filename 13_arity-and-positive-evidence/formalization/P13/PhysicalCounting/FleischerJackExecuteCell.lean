import P13.PhysicalCounting.FleischerJackJobRoute
import P13.PhysicalCounting.SameTapeGuardCall
import P13.PhysicalCounting.FleischerJackFinalReturn
import P13.PhysicalCounting.FleischerJackTransitionReturn

/-! Interpret each selected source job by physical calls. The final
flag is read on the literal source tape; an advance reads its
transition only when the flag is false. Both arms return the same
kind of aligned cell result for the separate bit writer. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open DiagnosticColumns

def fjPackAligned (c : FjCellCase) := alignedBankPhase (bankPlan (fjCellPlan c))
def fjNextLayerPlan : List BankInstruction := [.copy fjStateLayerCol fjNextLayerColumn,.inc fjNextLayerColumn]
def fjNextLayerAligned := alignedBankPhase (bankPlan fjNextLayerPlan)

def fjReadyAdvance := fjTransitionQuery.thenCall (fjNextLayerAligned.thenCall (fjPackAligned .advance))

def fjCellRunner : FjJobRoute→AlignedRoutine
  | .dead => fjPackAligned .dead
  | .reset => fjFinalQuery.thenCall
      (conditionalCall initZero [(fjFinalColumn,initZero,false)] (fjPackAligned .reset) (fjPackAligned .dead))
  | .advance => fjFinalQuery.thenCall
      (conditionalCall initZero [(fjFinalColumn,initZero,true)] fjReadyAdvance (fjPackAligned .dead))

def FjCellStable (k : Fin 128) : Prop :=
  k≠fjFinalColumn ∧ k≠fjSeekScratch ∧ ¬DfaReadTemp k ∧
  (∀ j,k≠fjTransitionRegister j) ∧ k≠fjCellColumn ∧ k≠productScratch ∧ k≠fjNextLayerColumn

instance (k : Fin 128) : Decidable (FjCellStable k) := by unfold FjCellStable DfaReadTemp; infer_instance

structure FjSourceRegisters (ws : List (Row 128)) (n m start : ℕ) : Prop where
  stateCount : bankNumbers ws initN=n
  letterCount : bankNumbers ws initM=m
  sourceWidth : bankNumbers ws initW=tableBitWidth n
  startState : bankNumbers ws initStartState=start
  zero : bankNumbers ws initZero=0
  one : bankNumbers ws fjFinalOne=1

private theorem FjSourceRegisters.transport {ws ys : List (Row 128)} {n m q₀ : ℕ}
    (H : FjSourceRegisters ws n m q₀)
    (h : ∀ k,FjCellStable k → bankNumbers ys k=bankNumbers ws k) :
    FjSourceRegisters ys n m q₀ :=
  ⟨(h _ (by decide)).trans H.stateCount,(h _ (by decide)).trans H.letterCount,
    (h _ (by decide)).trans H.sourceWidth,(h _ (by decide)).trans H.startState,
    (h _ (by decide)).trans H.zero,(h _ (by decide)).trans H.one⟩

private theorem not_transition_slot {k : Fin 128} (h : FjCellStable k) :
    k∉Set.range fjTransitionRegister := by rintro ⟨j,hj⟩; exact h.2.2.2.1 j hj.symm

theorem fj_pack_aligned_first {N : ℕ} (c : FjCellCase) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hZero : bankNumbers ws initZero=0) (hFit : fjCellResult c (bankNumbers ws)<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit, AlignedRun (fjPackAligned c) x i (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjCellColumn=fjCellResult c (bankNumbers ws) ∧
      (∀ k,FjCellStable k → bankNumbers out k=bankNumbers ws k) := by
  obtain ⟨u,out,debit,hRun,hData,hLen,hLeft,hRight,hNumbers⟩ :=
    aligned_bank_phase_first (P:=fun w v => bankPlanSafe w (fjCellPlan c) v)
      (F:=bankPlanEffect (fjCellPlan c)) (bank_plan_first (fjCellPlan c)) x i b t ws hL hRows hR
      (fj_cell_plan_safe c _ _ hZero hFit)
  exact ⟨u,out,debit,hRun,hData,hLen,hLeft,hRight,(congrFun hNumbers _).trans (fj_cell_plan_value c _ hZero),
    fun k hk => (congrFun hNumbers k).trans (fj_cell_plan_frame c _ _ hk.2.2.2.2.1 hk.2.2.2.2.2.1)⟩

private theorem fj_next_layer_aligned {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (h0 : bankNumbers ws initZero=0)
    (hFit : bankNumbers ws fjStateLayerCol+1<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit, AlignedRun fjNextLayerAligned x i (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjNextLayerColumn=bankNumbers ws fjStateLayerCol+1 ∧
      ∀ k,k≠fjNextLayerColumn → bankNumbers out k=bankNumbers ws k := by
  have safe : bankPlanSafe ws.length fjNextLayerPlan (bankNumbers ws) := by
    simp (disch := decide) [fjNextLayerPlan,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
      copyNumbers,h0,hFit]
  obtain ⟨u,out,debit,hRun,hData,hLen,hLeft,hRight,hNumbers⟩ :=
    aligned_bank_phase_first (P:=fun w v => bankPlanSafe w fjNextLayerPlan v)
      (F:=bankPlanEffect fjNextLayerPlan) (bank_plan_first fjNextLayerPlan) x i b t ws hL hRows hR safe
  refine ⟨u,out,debit,hRun,hData,hLen,hLeft,hRight,?_,?_⟩
  · simp [hNumbers,fjNextLayerPlan,bankPlanEffect,BankInstruction.effect,copyNumbers]
  · intro k hk
    simp [hNumbers,fjNextLayerPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,hk]

private theorem live_code_lt {n : ℕ} (q : Fin n) (k : ℕ) (hk : k<n) :
    k+n*q.val+1<fjStates n := by
  have h : n*(q.val+1)≤n*n := Nat.mul_le_mul_left _ q.isLt
  rw [Nat.mul_add,Nat.mul_one] at h
  unfold fjStates
  omega

theorem fj_advance_selected_first {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (q : Fin n) (a : Fin m) (k : Fin n) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hS : FjSourceRegisters ws n m q₀.val)
    (hq : bankNumbers ws fjReadState=q.val) (ha : bankNumbers ws fjReadLetter=a.val)
    (hk : bankNumbers ws fjStateLayerCol+1=k.val)
    (hW : tableBitWidth n<ws.length) (hFit : (encodeDfaSource d q₀ final).length<2^ws.length)
    (hSize : fjStates n<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    ∃ u out debit, AlignedRun fjReadyAdvance x 0 (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjCellColumn=n*(d q a).val+k.val+1 ∧
      (∀ j,FjCellStable j → bankNumbers out j=bankNumbers ws j) := by
  let x := dfaSourceInput d q₀ final
  obtain ⟨tA,ys,e,hA,hRowsA,hLenA,hLA,hRA,hSucc,hKeepA⟩ :=
    fj_transition_query_first d q₀ final q a b t ws hS.stateCount hS.letterCount hS.sourceWidth
      hq ha hS.zero hS.one hW hFit hL hRows hR
  have hKeepA' (j : Fin 128) (hj : FjCellStable j) : bankNumbers ys j=bankNumbers ws j :=
    hKeepA j hj.2.1 hj.2.2.1 (not_transition_slot hj)
  have hZ : bankNumbers ys initZero=0 := (hKeepA' _ (by decide)).trans hS.zero
  have hN : bankNumbers ys initN=n := (hKeepA' _ (by decide)).trans hS.stateCount
  have hK : bankNumbers ys fjStateLayerCol+1=k.val := by rw [hKeepA' _ (by decide),hk]
  have hFitK : bankNumbers ys fjStateLayerCol+1<2^ys.length := by
    rw [hK,hLenA]
    have hn : 0<n := Nat.zero_lt_of_lt q.isLt
    have hnn : n≤n*n := Nat.le_mul_of_pos_left n hn
    exact ((k.isLt.trans_le hnn).trans_le (Nat.le_succ _)).trans hSize
  obtain ⟨tB,zs,f,hB,hRowsB,hLenB,hLB,hRB,hNext,hKeepB⟩ :=
    fj_next_layer_aligned x 0 b tA ys hZ hFitK hLA hRowsA (by rwa [hLenA])
  have hCap : fjCellResult .advance (bankNumbers zs)<2^zs.length := by
    simp only [fjCellResult]
    rw [hNext,hK,hKeepB _ (by decide),hN,hKeepB _ (by decide),hSucc,hLenB,hLenA]
    exact (live_code_lt (d q a) k.val k.isLt).trans hSize
  obtain ⟨u,out,g,hC,hRowsC,hLenC,hLC,hRC,hGot,hKeepC⟩ :=
    fj_pack_aligned_first .advance x 0 b tB zs ((hKeepB _ (by decide)).trans hZ) hCap
      hLB hRowsB (by rwa [hLenB])
  rw [hLenA] at hB
  rw [hLenB,hLenA] at hC hRC
  simp only [fjCellResult] at hGot
  rw [hNext,hK,hKeepB _ (by decide),hN,hKeepB _ (by decide),hSucc] at hGot
  refine ⟨u,out,_,hA.then (hB.then hC),hRowsC,(hLenC.trans hLenB).trans hLenA,hLC,hRC,?_,?_⟩
  · simpa only [Nat.add_comm k.val] using hGot
  · intro j hj
    exact (hKeepC j hj).trans ((hKeepB j hj.2.2.2.2.2.2).trans (hKeepA' j hj))


def fjFinalGuard (expect : Bool) : List (RegisterTest 128) := [(fjFinalColumn,initZero,!expect)]

private theorem fj_final_guard_value (ws : List (Row 128)) (expect flag : Bool)
    (h0 : bankNumbers ws initZero=0) (hF : bankNumbers ws fjFinalColumn=(if flag then 1 else 0)) :
    (fjFinalGuard expect).all (registerTest ws)=(flag==expect) := by
  change value (column initZero ws)=0 at h0
  change value (column fjFinalColumn ws)=_ at hF
  cases expect <;> cases flag <;> simp [fjFinalGuard,registerTest,h0,hF]

private theorem fj_gate_first {N D : ℕ} (expect f : Bool) (A B : AlignedRoutine)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t u : ℕ→Symbol) (ws : List (Row 128))
    (h0 : bankNumbers ws initZero=0) (hF : bankNumbers ws fjFinalColumn=(if f then 1 else 0))
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker)
    (he : AlignedRun (selectedRoutine A B (f==expect)) x i (b+1) (b+1+128*ws.length) D t u) :
    AlignedRun (conditionalCall initZero (fjFinalGuard expect) A B) x i (b+1)
      (b+1+128*ws.length) ((4*(128*ws.length)+3)+1+D) t u := by
  have hh := conditional_call_same_tape initZero (fjFinalGuard expect) A B x i b t u ws hL hRows hR
    (by rw [fj_final_guard_value ws expect f h0 hF]; exact he)
  simpa [fjFinalGuard] using hh

def FjTypedJobReady {n m : ℕ} (ws : List (Row 128)) : FleischerJack.CellRead n m→Prop
  | .dead => True
  | .reset q => bankNumbers ws fjReadState=q.val
  | .advance q a k => bankNumbers ws fjReadState=q.val ∧ bankNumbers ws fjReadLetter=a.val ∧
      bankNumbers ws fjStateLayerCol+1=k.val

def fjTypedJobRoute {n m : ℕ} : FleischerJack.CellRead n m→FjJobRoute
  | .dead => .dead
  | .reset _ => .reset
  | .advance _ _ _ => .advance

set_option maxHeartbeats 850000 in
theorem fj_cell_interpret_first {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (job : FleischerJack.CellRead n m) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hS : FjSourceRegisters ws n m q₀.val) (hJob : FjTypedJobReady ws job)
    (hW : tableBitWidth n<ws.length) (hFit : (encodeDfaSource d q₀ final).length<2^ws.length)
    (hSize : fjStates n<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    ∃ u out debit, AlignedRun (fjCellRunner (fjTypedJobRoute job)) x 0 (b+1)
      (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjCellColumn=job.numeric.result n q₀.val
        (FleischerJack.numericStep d) (FleischerJack.numericFinal final) ∧
      (∀ j,FjCellStable j → bankNumbers out j=bankNumbers ws j) := by
  let x := dfaSourceInput d q₀ final
  have zFit (v : ℕ) : 0<2^v := Nat.two_pow_pos _
  cases job with
  | dead => exact fj_pack_aligned_first .dead x 0 b t ws hS.zero (zFit _) hL hRows hR
  | reset q =>
    have hState : bankNumbers ws fjReadState=q.val := hJob
    obtain ⟨tA,ys,e,hA,hRowsA,hLenA,hLA,hRA,hF,hKeepA⟩ :=
      fj_final_query_first d q₀ final q b t ws hS.stateCount hS.letterCount hS.sourceWidth hState
        hS.zero hS.one hFit hL hRows hR
    have hKeepA' (j : Fin 128) (hj : FjCellStable j) : bankNumbers ys j=bankNumbers ws j :=
      hKeepA j hj.1 hj.2.1 hj.2.2.1
    have hHead := hS.transport hKeepA'
    let c := if final q then FjCellCase.reset else FjCellCase.dead
    have hCR : fjCellResult c (bankNumbers ys)=(if final q then n*q₀.val+1 else 0) := by
      cases hf : final q <;> simp [c,hf,fjCellResult,hHead.stateCount,hHead.startState]
    have hCap : fjCellResult c (bankNumbers ys)<2^ys.length := by
      rw [hCR,hLenA]
      cases hf : final q
      · exact zFit _
      · simpa only [hf,if_true,zero_add] using
          (live_code_lt q₀ 0 (Nat.zero_lt_of_lt q₀.isLt)).trans hSize
    obtain ⟨u,out,f,hB,hRowsB,hLenB,hLB,hRB,hV,hKeepB⟩ :=
      fj_pack_aligned_first c x 0 b tA ys hHead.zero hCap hLA hRowsA (by rwa [hLenA])
    have hSelect : selectedRoutine (fjPackAligned .reset) (fjPackAligned .dead) (final q==true)=
        fjPackAligned c := by cases hf : final q <;> simp [c,hf,selectedRoutine]
    have hGate := fj_gate_first true (final q) (fjPackAligned .reset) (fjPackAligned .dead)
      x 0 b tA u ys hHead.zero hF hLA hRowsA (by rwa [hLenA]) (hSelect.symm ▸ hB)
    rw [hLenA] at hGate hRB
    refine ⟨u,out,_,hA.then hGate,hRowsB,hLenB.trans hLenA,hLB,hRB,?_,?_⟩
    · rw [hV,hCR]
      simp [FleischerJack.CellRead.numeric,FleischerJack.NumericJob.result,FleischerJack.numericFinal,q.isLt]
    · exact fun j hj => (hKeepB j hj).trans (hKeepA' j hj)
  | advance q a k =>
    have hArgs : bankNumbers ws fjReadState=q.val ∧ bankNumbers ws fjReadLetter=a.val ∧
        bankNumbers ws fjStateLayerCol+1=k.val := hJob
    obtain ⟨tA,ys,e,hA,hRowsA,hLenA,hLA,hRA,hF,hKeepA⟩ :=
      fj_final_query_first d q₀ final q b t ws hS.stateCount hS.letterCount hS.sourceWidth hArgs.1
        hS.zero hS.one hFit hL hRows hR
    have hKeepA' (j : Fin 128) (hj : FjCellStable j) : bankNumbers ys j=bankNumbers ws j :=
      hKeepA j hj.1 hj.2.1 hj.2.2.1
    have hHead := hS.transport hKeepA'
    have hSelected :
        ∃ u out f, AlignedRun (selectedRoutine fjReadyAdvance (fjPackAligned .dead) (final q==false))
          x 0 (b+1) (b+1+128*ys.length) f tA u ∧
          Rows u (b+1) out ∧ out.length=ys.length ∧ u b=marker ∧ u (b+1+128*ys.length)=marker ∧
          bankNumbers out fjCellColumn=(if final q then 0 else n*(d q a).val+k.val+1) ∧
          (∀ j,FjCellStable j → bankNumbers out j=bankNumbers ys j) := by
      cases hf : final q
      · simp only [hf,beq_self_eq_true,selectedRoutine,Bool.false_eq_true,if_false]
        refine fj_advance_selected_first d q₀ final q a k b tA ys hHead ?_ ?_ ?_ ?_ ?_ ?_ hLA hRowsA ?_
        · exact (hKeepA' _ (by decide)).trans hArgs.1
        · exact (hKeepA' _ (by decide)).trans hArgs.2.1
        · rw [hKeepA' _ (by decide),hArgs.2.2]
        all_goals rwa [hLenA]
      · simp only [hf,show (true == false)=false from rfl,selectedRoutine,if_true]
        exact fj_pack_aligned_first .dead x 0 b tA ys hHead.zero (zFit _) hLA hRowsA (by rwa [hLenA])
    obtain ⟨u,out,f,hB,hRowsB,hLenB,hLB,hRB,hV,hKeepB⟩ := hSelected
    have hGate := fj_gate_first false (final q) fjReadyAdvance (fjPackAligned .dead) x 0 b tA u ys
      hHead.zero hF hLA hRowsA (by rwa [hLenA]) hB
    rw [hLenA] at hGate hRB
    refine ⟨u,out,_,hA.then hGate,hRowsB,hLenB.trans hLenA,hLB,hRB,?_,?_⟩
    · rw [hV]
      simp [FleischerJack.CellRead.numeric,FleischerJack.NumericJob.result,FleischerJack.numericStep,
        FleischerJack.numericFinal,q.isLt,a.isLt]
    · exact fun j hj => (hKeepB j hj).trans (hKeepA' j hj)


theorem fj_route_ready {n m : ℕ} (ws : List (Row 128)) (p a : ℕ)
    (job : FleischerJack.CellRead n m) (route : FjJobRoute)
    (hJ : fjRouteJob n p a route=job.numeric)
    (hq : bankNumbers ws fjReadState=(p-1)/n)
    (ha : bankNumbers ws fjReadLetter=a/n)
    (hk : bankNumbers ws fjStateLayerCol=(p-1)%n) :
    fjTypedJobRoute job=route ∧ FjTypedJobReady ws job := by
  cases route <;> cases job <;> simp [fjTypedJobRoute,FjTypedJobReady,fjRouteJob,FleischerJack.CellRead.numeric] at hJ ⊢
  · exact hq.trans hJ
  · obtain ⟨hQ,hA,hK⟩ := hJ
    exact ⟨hq.trans hQ,ha.trans hA,by rw [hk,hK]⟩

def fjGuardedEval := fjJobGuards.calls initZero fjCellRunner

set_option maxHeartbeats 800000 in
theorem fj_guarded_cell_first {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (p : Fin (n*n+1)) (a : Fin (m*n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hS : FjSourceRegisters ws n m q₀.val) (hGuard : FjJobGuardValues ws n m p.val a.val)
    (hQ : bankNumbers ws fjReadState=(p.val-1)/n) (hA : bankNumbers ws fjReadLetter=a.val/n)
    (hW : tableBitWidth n<ws.length) (hFit : (encodeDfaSource d q₀ final).length<2^ws.length)
    (hSize : fjStates n<2^ws.length) (hL : t b=marker) (hRows : Rows t (b+1) ws)
    (hR : t (b+1+128*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    ∃ u out debit, AlignedRun fjGuardedEval x 0 (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjCellColumn=(FleischerJack.table d q₀ final p a).val ∧
      (∀ k,FjCellStable k → bankNumbers out k=bankNumbers ws k) := by
  let x := dfaSourceInput d q₀ final
  let j := FleischerJack.cellRead p a
  let r := fjJobGuards.select ws
  have hn : 0<n := Nat.zero_lt_of_lt q₀.isLt
  have hExact := (fj_job_route_exact ws n m p.val a.val hn a.isLt hGuard).trans (FleischerJack.numeric_job_exact p a)
  obtain ⟨hRoute,hReady⟩ := fj_route_ready ws p.val a.val j r hExact hQ hA hGuard.2.2.2.2.2.1
  obtain ⟨u,out,debit,hBody,hData,hLen,hLeft,hRight,hVal,hKeep⟩ :=
    fj_cell_interpret_first d q₀ final j b t ws hS hReady hW hFit hSize hL hRows hR
  rw [hRoute] at hBody
  have hRun := GuardTree.correct_one_trace fjJobGuards initZero fjCellRunner (fun _ => debit) x 0
    b t u ws hL hRows hR hBody
  have hValTable : j.numeric.result n q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final)=
      (FleischerJack.table d q₀ final p a).val := by
    rw [←FleischerJack.numeric_job_exact]
    exact FleischerJack.numeric_cell_value d q₀ final p a
  exact ⟨u,out,_,hRun,hData,hLen,hLeft,hRight,hVal.trans hValTable,hKeep⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
