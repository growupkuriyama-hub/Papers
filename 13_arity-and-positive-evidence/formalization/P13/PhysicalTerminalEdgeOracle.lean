import P13.PhysicalRunningEdgeFromRaw
import P13.PhysicalDiagnosticKinds

/-! Physical edges touching the reserved start or accept code.
Entry checks the target ticket then reads one literal letter edge.
Exit checks the final phase and diagonal without reading a cell. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def OutsideEdgeWork {C : ℕ} (L : RunningEdgeLayout C) (k : Fin C) : Prop :=
  k∉Set.range L.left ∧ k∉Set.range L.right ∧ k∉Set.range L.e ∧ k≠L.prev ∧ k≠L.output

def CallerEdgeAnswer {C : ℕ} (L : RunningEdgeLayout C) (origin : ℕ)
    (ws : List (Row C)) (ok : Bool) (t : ℕ→Symbol) : Prop :=
  ∃ out, Rows t (origin+1) out ∧ out.length=ws.length ∧
    value (column L.output out)=(if ok then 1 else 0) ∧
    (∀ k,OutsideEdgeWork L k → column k out=column k ws) ∧
    t origin=marker ∧ t (origin+1+C*ws.length)=marker

theorem EdgeAnswer.caller {C : ℕ} {L : RunningEdgeLayout C} {b : ℕ} {ws : List (Row C)}
    {ok : Bool} {t : ℕ→Symbol} (h : EdgeAnswer L b ws ok t) : CallerEdgeAnswer L b ws ok t := by
  obtain ⟨out,hRows,hLen,hVal,hFrame,hL,hR⟩ := h
  exact ⟨out,hRows,hLen,hVal,(fun k hk => hFrame k hk.2.2.1 hk.2.2.2.2),hL,hR⟩

theorem CallerEdgeAnswer.rebase {C : ℕ} {L : RunningEdgeLayout C} {b : ℕ}
    {mid ws : List (Row C)} {ok : Bool} {t : ℕ→Symbol} (h : CallerEdgeAnswer L b mid ok t)
    (hLen : mid.length=ws.length) (hKeep : ∀ k,OutsideEdgeWork L k → column k mid=column k ws) :
    CallerEdgeAnswer L b ws ok t := by
  obtain ⟨out,hRows,hN,hVal,hFrame,hL,hR⟩ := h
  rw [hLen] at hN hR
  exact ⟨out,hRows,hN,hVal,(fun k hk => (hFrame k hk).trans (hKeep k hk)),hL,hR⟩

theorem field_tests_local {C : ℕ} (ws : List (Row C)) (tests : List FieldTest)
    (reg : GuardPort→Fin C) (vals : GuardPort→ℕ)
    (h : ∀ t∈tests,value (column (reg t.1) ws)=vals t.1 ∧ value (column (reg t.2.1) ws)=vals t.2.1) :
    (guardRegisters reg tests).all (registerTest ws)=testFields vals tests := by
  induction tests with
  | nil => rfl
  | cons q qs ih =>
    have hq := h q (by simp)
    have hp := ih (fun t ht => h t (.tail _ ht))
    change (registerTest ws (reg q.1,reg q.2.1,q.2.2) && (guardRegisters reg qs).all (registerTest ws))=
      (fieldTest vals q && testFields vals qs)
    rw [hp]
    simp only [registerTest,fieldTest,hq.1,hq.2]

def RunningEdgeLayout.entryLayout {C : ℕ} (L : RunningEdgeLayout C) : TableQueryLayout C :=
  ⟨L.e,L.zero,L.stride,L.right (fieldColumn .a),L.right (fieldColumn .p),L.width,L.one,
    L.right (fieldColumn .q),L.right (fieldColumn .x),L.right (fieldColumn .y),L.output⟩

def RunningEdgeLayout.entryGate {C : ℕ} (L : RunningEdgeLayout C) :=
  guardRegisters L.port beginGuard

def RunningEdgeLayout.finishGate {C : ℕ} (L : RunningEdgeLayout C) :=
  guardRegisters L.port acceptGuard

def RunningEdgeLayout.entryCall {C : ℕ} (L : RunningEdgeLayout C) : AlignedRoutine :=
  (rawDiagnosticRunning L.right L.two).thenCall
    (conditionalCall L.zero L.entryGate (preparedTableOracle L.entryLayout false) (L.job .reject))

def RunningEdgeLayout.finishCall {C : ℕ} (L : RunningEdgeLayout C) : AlignedRoutine :=
  (rawDiagnosticRunning L.left L.two).thenCall
    (conditionalCall L.zero L.finishGate (L.job .accept) (L.job .reject))

theorem begin_guard_on_decoded {C n m b : ℕ} (L : RunningEdgeLayout C) (u : RunningFields n m b)
    (ws : List (Row C)) (hNew : readOrdinalFields L.right ws=expectedFields u)
    (hZ : value (column L.zero ws)=0) (hF : value (column L.full ws)=b) :
    L.entryGate.all (registerTest ws)=testFields (portValue u u) beginGuard := by
  apply field_tests_local
  intro t ht
  simp only [beginGuard,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ⟨decoded_field_register L.right u ws hNew .p,decoded_field_register L.right u ws hNew .q⟩
  · exact ⟨decoded_field_register L.right u ws hNew .a,decoded_field_register L.right u ws hNew .b⟩
  · exact ⟨decoded_field_register L.right u ws hNew .phase,hZ⟩
  · exact ⟨decoded_field_register L.right u ws hNew .fuel,hF⟩

theorem accept_guard_on_decoded {C n m b : ℕ} (L : RunningEdgeLayout C) (u : RunningFields n m b)
    (ws : List (Row C)) (hOld : readOrdinalFields L.left ws=expectedFields u)
    (hT : value (column L.two ws)=2) :
    L.finishGate.all (registerTest ws)=testFields (portValue u u) acceptGuard := by
  apply field_tests_local
  intro t ht
  simp only [acceptGuard,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨decoded_field_register L.left u ws hOld .phase,hT⟩
  · exact ⟨decoded_field_register L.left u ws hOld .x,decoded_field_register L.left u ws hOld .z⟩
  · exact ⟨decoded_field_register L.left u ws hOld .y,decoded_field_register L.left u ws hOld .z⟩

def TerminalLeafDebit {C n m b : ℕ} (L : RunningEdgeLayout C) (u : RunningFields n m b)
    (rows w : ℕ) : ℕ :=
   (4*(C*rows)+3)+L.entryLayout.plan.length*(4*(C*rows)+3)+1+
     letterCallDebit C rows n m w (fieldValue u .p) (fieldValue u .q) (fieldValue u .a)

theorem physical_entry_prefix_edge_first {C inputN n m w b : ℕ} (L : RunningEdgeLayout C) (u : RunningFields n m b)
    (hProtect : ∀ k∈L.entryLayout.sources,k∉Set.range L.e)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.right)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin inputN→Bool) (table : DensePrefix x w d)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (hU : readyOrdinal L.right u ws)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hWidth : value (column L.width ws)=w)
    (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ z, AlignedRun L.entryCall x 0 (origin+1) (origin+1+C*ws.length)
      (ordinalFieldDebit u C ws.length+1+
        (L.entryGate.length*(4*(C*ws.length)+3)+1+TerminalLeafDebit L u ws.length w)) t z ∧
      CallerEdgeAnswer L origin ws (enabledIndexed d start (some (some u))) z := by
  obtain ⟨s,mid,hRun,hRows,hN,hFields,hKeep,hL,hR⟩ :=
    field_ordinal_decode L.right L.two u x 0 origin t ws hT hU hl hw hr
  have copy_const (k : Fin C) (hk : k∈L.callerConsts) : value (column k mid)=value (column k ws) :=
    congrArg value (hKeep k (hConst k hk))
  have hz := (copy_const _ (by simp [RunningEdgeLayout.callerConsts])).trans hZ
  have ho := (copy_const _ (by simp [RunningEdgeLayout.callerConsts])).trans hO
  have hf := (copy_const _ (by simp [RunningEdgeLayout.callerConsts])).trans hF
  have hw' := (copy_const _ (by simp [RunningEdgeLayout.callerConsts])).trans hWidth
  have hs := (copy_const _ (by simp [RunningEdgeLayout.callerConsts])).trans hStride
  have hG := begin_guard_on_decoded L u mid hFields hz hf
  have hRM : s (origin+1+C*mid.length)=marker := by rw [hN]; exact hR
  let result := enabledIndexed d start (some (some u))
  let post := CallerEdgeAnswer L origin ws result
  let read := preparedTableOracle L.entryLayout false
  let reject := L.job .reject
  have hSelected : ∀ y, Rows y (origin+1) mid → (∀ p,p≤origin ∨ origin+C*mid.length<p → y p=s p) →
      ∃ z, AlignedRun (selectedRoutine read reject (L.entryGate.all (registerTest mid))) x 0
          (origin+1) (origin+1+C*mid.length) (TerminalLeafDebit L u mid.length w) y z ∧ post z := by
    intro y hY hFrame
    have hYL := (hFrame origin (.inl le_rfl)).trans hL
    have hYR := (hFrame _ (.inr (by omega))).trans hRM
    have hResultTrue (htrue : L.entryGate.all (registerTest mid)=true) :
        result=(decide (pairStep d u.2.1.pair u.2.1.a=u.2.2.1) : Bool) := by
      unfold result
      rw [←edge_job_exact,←guarded_edge_job_exact]
      change evaluateEdgeJob d (if testFields (portValue u u) beginGuard then
        .letter u.2.1.pair u.2.2.1 u.2.1.a else .fixed false)=_
      rw [hG.symm.trans htrue]
      rfl
    by_cases hOK : L.entryGate.all (registerTest mid)=true
    · rw [hOK]
      have hData : L.entryLayout.hasInput (.one u.2.1.a) w u.2.1.pair.1 u.2.1.pair.2 u.2.2.1.1 u.2.2.1.2 mid :=
        ⟨hz,hs,decoded_field_register L.right u mid hFields .a,decoded_field_register L.right u mid hFields .p,
          hw',ho,decoded_field_register L.right u mid hFields .q,decoded_field_register L.right u mid hFields .x,
          decoded_field_register L.right u mid hFields .y⟩
      obtain ⟨z,out,hLeaf,hOut,hLen,hVal,hLeafFrame,hZL,hZR⟩ :=
        prepared_prefix_table_oracle L.entryLayout hProtect h d x table u.2.1.pair.1 u.2.1.pair.2 u.2.2.1.1 u.2.2.1.2
          (.one u.2.1.a) origin y mid hWpos hData (hN.symm ▸ hFit) (hN.symm ▸ hCap) hYL hY hYR
      have hLe : L.entryLayout.plan.length*(4*(C*mid.length)+3)+1+
          letterCallDebit C mid.length n m w u.2.1.pair.1.val u.2.1.pair.2.val u.2.1.a.val≤
          TerminalLeafDebit L u mid.length w := by
        dsimp only [TerminalLeafDebit,fieldValue]
        omega
      rw [hN] at hLen hZR
      refine ⟨z,hLeaf.weaken_debit hLe,out,hOut,hLen,?_,?_,hZL,hZR⟩
      · rw [hResultTrue hOK]
        exact hVal
      · intro k hk
        exact (hLeafFrame k hk.2.2.1 hk.2.2.2.2).trans (hKeep k hk.2.1)
    · have hNO := Bool.eq_false_of_not_eq_true hOK
      rw [hNO]
      have hResultFalse : result=false := by
        unfold result
        rw [←edge_job_exact,←guarded_edge_job_exact]
        change evaluateEdgeJob d (if testFields (portValue u u) beginGuard then
          .letter u.2.1.pair u.2.2.1 u.2.1.a else .fixed false)=false
        rw [hG.symm.trans hNO]
        rfl
      obtain ⟨z,hLeaf,hPost⟩ := answer_constant_first L x false origin y mid hz ho hYL hY hYR
      have hLe : 4*(C*mid.length)+3≤TerminalLeafDebit L u mid.length w := by
        unfold TerminalLeafDebit
        omega
      refine ⟨z,hLeaf.weaken_debit hLe,?_⟩
      unfold post
      rw [hResultFalse]
      exact hPost.caller.rebase hN (fun k hk => hKeep k hk.2.1)
  obtain ⟨z,hTail,hPost⟩ := conditional_guard_call L.zero L.entryGate read reject x 0 origin s mid
    post hL hRows hRM hSelected
  rw [hN] at hTail
  exact ⟨z,hRun.then hTail,hPost⟩

theorem physical_entry_edge_first {C n m w b : ℕ} (L : RunningEdgeLayout C) (u : RunningFields n m b)
    (hProtect : ∀ k∈L.entryLayout.sources,k∉Set.range L.e)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.right)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (hU : readyOrdinal L.right u ws)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hWidth : value (column L.width ws)=w)
    (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ z, AlignedRun L.entryCall (raw h d) 0 (origin+1) (origin+1+C*ws.length)
      (ordinalFieldDebit u C ws.length+1+
        (L.entryGate.length*(4*(C*ws.length)+3)+1+TerminalLeafDebit L u ws.length w)) t z ∧
      CallerEdgeAnswer L origin ws (enabledIndexed d start (some (some u))) z := by
  exact physical_entry_prefix_edge_first L u hProtect hConst h d (raw h d) (raw_dense_prefix h d) origin t ws hU hZ hO hT hF hWidth hStride hWpos hFit hCap hl hw hr

theorem physical_finish_edge_first {C n m b l : ℕ} (L : RunningEdgeLayout C) (u : RunningFields n m b)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.left)
    (d : Fin n→Fin m→Fin n) (x : Fin l→Bool)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (hU : readyOrdinal L.left u ws)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ z, AlignedRun L.finishCall x 0 (origin+1) (origin+1+C*ws.length)
      (ordinalFieldDebit u C ws.length+1+
        (L.finishGate.length*(4*(C*ws.length)+3)+1+(4*(C*ws.length)+3))) t z ∧
      CallerEdgeAnswer L origin ws (enabledIndexed d (some (some u)) accept) z := by
  -- This case needs no access to the transition table. The constant
  -- publication call is uniform in the literal input contents.
  obtain ⟨s,mid,hRun,hRows,hN,hFields,hKeep,hL,hR⟩ :=
    field_ordinal_decode L.left L.two u x 0 origin t ws hT hU hl hw hr
  have copy_const (k : Fin C) (hk : k∈L.callerConsts) : value (column k mid)=value (column k ws) :=
    congrArg value (hKeep k (hConst k hk))
  have hz := (copy_const _ (by simp [RunningEdgeLayout.callerConsts])).trans hZ
  have ho := (copy_const _ (by simp [RunningEdgeLayout.callerConsts])).trans hO
  have ht := (copy_const _ (by simp [RunningEdgeLayout.callerConsts])).trans hT
  have hG := accept_guard_on_decoded L u mid hFields ht
  have hRM : s (origin+1+C*mid.length)=marker := by rw [hN]; exact hR
  let result := enabledIndexed d (some (some u)) accept
  let post := CallerEdgeAnswer L origin ws result
  have hResult : result=L.finishGate.all (registerTest mid) := by
    unfold result
    rw [←edge_job_exact,←guarded_edge_job_exact,hG]
    rfl
  have hSelected : ∀ y, Rows y (origin+1) mid → (∀ p,p≤origin ∨ origin+C*mid.length<p → y p=s p) →
      ∃ z, AlignedRun (selectedRoutine (L.job .accept) (L.job .reject) (L.finishGate.all (registerTest mid)))
          x 0 (origin+1) (origin+1+C*mid.length) (4*(C*mid.length)+3) y z ∧ post z := by
    intro y hY hFrame
    have hYL := (hFrame origin (.inl le_rfl)).trans hL
    have hYR := (hFrame _ (.inr (by omega))).trans hRM
    let truth := L.finishGate.all (registerTest mid)
    obtain ⟨z,hC,hPost⟩ := answer_constant_first L x truth origin y mid hz ho hYL hY hYR
    have hCase : selectedRoutine (L.job .accept) (L.job .reject) truth=
        L.job (if truth then .accept else .reject) := by cases truth <;> rfl
    refine ⟨z,hCase.symm ▸ hC,?_⟩
    unfold post
    rw [hResult]
    exact hPost.caller.rebase hN (fun k hk => hKeep k hk.1)
  obtain ⟨z,hTail,hPost⟩ := conditional_guard_call L.zero L.finishGate (L.job .accept) (L.job .reject)
    x 0 origin s mid post hL hRows hRM hSelected
  rw [hN] at hTail
  exact ⟨z,hRun.then hTail,hPost⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
