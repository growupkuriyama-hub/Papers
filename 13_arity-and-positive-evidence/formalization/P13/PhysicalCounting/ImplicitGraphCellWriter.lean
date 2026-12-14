import P13.PhysicalCounting.ImplicitPhysicalGraphQuery
import P13.PhysicalCounting.ImplicitGraphPrepare

/-! Plug the physically implicit record into the existing DFA cell
and bit writers. The supplied prepared metadata is now a real entry
condition rather than an arbitrary numerical oracle. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)
open DiagnosticColumns

instance (j : Fin 128) : Decidable (ImplicitWriterStable j) := by
  unfold ImplicitWriterStable
  infer_instance

def GraphQueryWithMetadata {N n : ℕ} (Q : AlignedRoutine) (x : Fin N→Bool)
    (mode : DfaRecord) (e : Fin n→Fin n→Bool) (target : Fin n) (P : List (Row 128)→Prop) : Prop :=
  ∀ (p a : Fin n) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)),
    bankNumbers ws initN=n → bankNumbers ws initM=n → bankNumbers ws initW=1 →
    bankNumbers ws fjReadState=p.val → bankNumbers ws fjReadLetter=a.val →
    bankNumbers ws initZero=0 → bankNumbers ws fjDivOneCol=1 →
    N<2^ws.length → P ws → t b=marker → Rows t (b+1) ws → t (b+1+128*ws.length)=marker →
    ∃ u out debit, AlignedRun Q x 0 (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjFinalColumn=(if graphRecordBit mode e target p a then 1 else 0) ∧
      ∀ k, ImplicitWriterStable k → bankNumbers out k=bankNumbers ws k

theorem physical_graph_query_with_metadata {q c N k : ℕ} (M : Program q c) (hq : 0<q)
    (x : Fin N→Bool) (mode : DfaRecord) :
    GraphQueryWithMetadata (implicitPhysicalGraphQuery M hq mode) x mode
      (dagEdge (k:=k) M x) (dagLast q N k) (fun ws => ImplicitQueryMetadata ws q N k) := by
  intro p a b t ws hN _ _ hP hZ h0 h1 _ hMeta hL hRows hR
  exact (implicit_physical_graph_query_first M hq x mode p a b t ws hMeta.configurationCount hN
    hMeta.inputRadix hMeta.workRadix hMeta.tapeRadix hP hZ h0 h1 hL hRows hR).trace

set_option maxHeartbeats 2000000 in
theorem graph_selected_cell_with_metadata {N n : ℕ} {P : List (Row 128)→Prop} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (Q : AlignedRoutine) (x : Fin N→Bool) (target : Fin n)
    (query : GraphQueryWithMetadata Q x mode e target P) (p : Fin (n+1)) (a : Fin n)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=n) (hW : bankNumbers ws initW=1)
    (hRow : bankNumbers ws fjReadState=p.val) (hCol : bankNumbers ws fjReadLetter=a.val)
    (hZ : bankNumbers ws initZero=0) (hOne : bankNumbers ws fjDivOneCol=1)
    (hFit : N<2^ws.length) (hP : P ws)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit, AlignedRun (graphCellWith mode Q) x 0 (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjCellColumn=graphCellResult mode e target p a ∧
      ∀ k,ImplicitWriterStable k → bankNumbers out k=bankNumbers ws k := by
  let cap := b+1+128*ws.length
  have hGuard : graphSinkGuard.all (registerTest ws)=decide (p.val=n) := by
    have h : ∀ k,value (column k ws)=bankNumbers ws k := fun _ => rfl
    simp [graphSinkGuard,registerTest,h,hRow,hN]
  by_cases hp : p.val<n
  · let q : Fin n := ⟨p.val,hp⟩
    let f := graphRecordBit mode e target q a
    obtain ⟨tA,wA,d,hQA,hDataA,hLenA,hLA,hRA,hF,hKeepA⟩ :=
      query q a b t ws hN hM hW hRow hCol hZ hOne hFit hP hL hRows hR
    have keep (k : Fin 128) (hk : ImplicitWriterStable k) : bankNumbers wA k=bankNumbers ws k :=
      hKeepA k hk
    have hz := (keep initZero (by decide)).trans hZ
    obtain ⟨u,out,d',hCh,hData,hLen,hLB,hRB,hC,hKeepB⟩ :=
      graph_choose_first mode f x 0 b tA wA hz hF hLA hDataA (by rwa [hLenA])
    rw [hLenA] at hCh hRB
    have hOff : graphSinkGuard.all (registerTest ws)=false := by
      rw [hGuard]; exact decide_eq_false (by omega)
    have hSel : AlignedRun (selectedRoutine (graphCellCopy (graphFalseSource mode))
        (Q.thenCall (graphChoose mode)) (graphSinkGuard.all (registerTest ws)))
        x 0 (b+1) cap (d+d'+1) t u := by
      rw [hOff]
      simpa only [Nat.add_right_comm] using hQA.then hCh
    refine ⟨u,out,_,conditional_call_same_tape initZero graphSinkGuard _ _ x 0 b t u ws
      hL hRows hR hSel,hData,hLen.trans hLenA,hLB,hRB,?_,fun k hk => (hKeepB k hk.1.1).trans (keep k hk)⟩
    change bankNumbers out fjCellColumn=graphCellResult mode e target p a
    rw [hC]
    cases mode
    · change bankNumbers wA (if decide (q=target) then graphTrueSource .finalFlag
          else graphFalseSource .finalFlag)=(if final target p then 1 else 0)
      have hpq : p=live target ↔ q=target := by
        constructor
        · intro h
          exact Fin.ext (congrArg (fun z : Fin (n+1) => z.val) h)
        · intro h
          exact Fin.ext (congrArg (fun z : Fin n => z.val) h)
      simp only [final,hpq]
      cases he : decide (q=target)
      · simpa [he,graphFalseSource] using (keep initZero (by decide)).trans hZ
      · simpa [he,graphTrueSource] using (keep fjDivOneCol (by decide)).trans hOne
    · change bankNumbers wA (if e q a then graphTrueSource .transition else graphFalseSource .transition)=(step e p a).val
      unfold step
      simp only [dif_pos hp]
      cases he : e q a
      · simpa [he,graphFalseSource,q,sink] using (keep initN (by decide)).trans hN
      · simpa [he,graphTrueSource,q,live] using (keep fjReadLetter (by decide)).trans hCol
  · have he : p.val=n := by have := p.isLt; omega
    have hOn : graphSinkGuard.all (registerTest ws)=true := by simp [hGuard,he]
    obtain ⟨u,out,d,hA,hData,hLen,hLA,hRA,hC,hKeep⟩ :=
      graph_cell_copy_first x 0 b t ws (graphFalseSource mode) hL hRows hR
    have hSel : AlignedRun (selectedRoutine (graphCellCopy (graphFalseSource mode))
        (Q.thenCall (graphChoose mode)) (graphSinkGuard.all (registerTest ws)))
        x 0 (b+1) cap d t u := by
      rw [hOn]
      exact hA
    refine ⟨u,out,_,conditional_call_same_tape initZero graphSinkGuard _ _ x 0 b t u ws
      hL hRows hR hSel,hData,hLen,hLA,hRA,?_,fun k hk => hKeep k hk.1.1⟩
    rw [hC]
    cases mode
    · have hq : p≠live target := by
        intro h
        have h' : p.val=target.val := congrArg Fin.val h
        have := target.isLt
        omega
      simp only [graphFalseSource,graphCellResult,final,decide_eq_false hq,if_false]
      exact hZ
    · simpa [graphFalseSource,graphCellResult,step,hp,sink] using hN


theorem graph_selected_bit_with_metadata {N n : ℕ} {P : List (Row 128)→Prop} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (Q : AlignedRoutine) (x : Fin N→Bool) (target : Fin n)
    (query : GraphQueryWithMetadata Q x mode e target P) (p : Fin (n+1)) (a : Fin n)
    (b j : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=n) (hW : bankNumbers ws initW=1)
    (hRow : bankNumbers ws fjReadState=p.val) (hCol : bankNumbers ws fjReadLetter=a.val)
    (hZ : bankNumbers ws initZero=0) (hOne : bankNumbers ws fjDivOneCol=1)
    (hBit : bankNumbers ws fjBitRemainderCol=j) (hBitFit : j<ws.length)
    (hFit : N<2^ws.length) (hP : P ws)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit pc, WriterCall (graphSelectedBitWriterWith mode Q) x (graphSelectedBitExitWith mode Q)
      (b+1+128*ws.length) debit (alignedAt (graphSelectedBitWriterWith mode Q).machine.initial 0 (b+1) t)
      (alignedAt pc 0 (b+1) u) [(graphCellResult mode e target p a).testBit j] ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      ∀ k,ImplicitWriterStable k → FjBitStable k → bankNumbers out k=bankNumbers ws k := by
  obtain ⟨tA,wA,da,hA,hDataA,hLenA,hLA,hRA,hCell,hKeepA⟩ :=
    graph_selected_cell_with_metadata mode e Q x target query p a b t ws hN hM hW hRow hCol hZ hOne hFit hP hL hRows hR
  obtain ⟨u,out,db,pc,hB,hDataB,hLenB,hLB,hRB,hKeepB⟩ :=
    fj_emit_bit_first x 0 b tA wA j ((hKeepA _ (by decide)).trans hZ)
      ((hKeepA _ (by decide)).trans hOne) ((hKeepA _ (by decide)).trans hBit)
      (by rwa [hLenA]) hLA hDataA (by rwa [hLenA])
  rw [hLenA,hCell] at hB
  rw [hLenA] at hRB
  obtain ⟨_,hSilent⟩ := hA.silent_call
  have hOut := WriterCall.link (resume:=fun _ => fjEmitReady.machine.initial) 0 hSilent hB
  exact ⟨u,out,_,rightPC pc,hOut,hDataB,hLenB.trans hLenA,hLB,hRB,
    fun k hk hkb => (hKeepB k hkb).trans (hKeepA k hk)⟩

end P13.Diagnostics.ReachabilityDFA
