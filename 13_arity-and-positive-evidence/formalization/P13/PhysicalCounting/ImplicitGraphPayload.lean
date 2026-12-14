import P13.PhysicalCounting.ImplicitGraphCellWriter
import P13.PhysicalCounting.ReachabilityGraphQueryFooter

/-! The record metadata survives the ordinal decoder, physical
query, emitted bit, increment and unchanged stopping test. The
whole output loop can therefore use it at every cell, not merely
at the initially prepared ordinal. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker)
open DiagnosticColumns

private def MetadataColumn (j : Fin 128) : Prop :=
  j=implicitStateCount ∨ j=implicitRadixInput ∨ j=implicitRadixWork ∨ j=implicitRadixTape

private instance (j : Fin 128) : Decidable (MetadataColumn j) := by unfold MetadataColumn; infer_instance

private theorem ImplicitQueryMetadata.keep {q N k : ℕ} {ws out : List (Row 128)}
    (h : ImplicitQueryMetadata ws q N k) (keep : ∀ j,MetadataColumn j→bankNumbers out j=bankNumbers ws j) :
    ImplicitQueryMetadata out q N k :=
  ⟨(keep _ (by decide)).trans h.configurationCount,(keep _ (by decide)).trans h.inputRadix,
    (keep _ (by decide)).trans h.workRadix,(keep _ (by decide)).trans h.tapeRadix⟩

private theorem metadata_decode (j : Fin 128) (hj : MetadataColumn j) : GraphDecodeStable j := by
  unfold MetadataColumn at hj
  rcases hj with e|e|e|e <;> subst j <;> decide

private theorem metadata_emit (j : Fin 128) (hj : MetadataColumn j) :
    ImplicitWriterStable j ∧ FjBitStable j := by
  unfold MetadataColumn at hj
  rcases hj with e|e|e|e <;> subst j <;> decide

private theorem payload_bank_kept_high {ws out : List (Row 128)} {n start idx : ℕ}
    (h : GraphPayloadBank ws n start idx)
    (hKeep : ∀ j,ImplicitWriterStable j→FjBitStable j→bankNumbers out j=bankNumbers ws j) :
    GraphPayloadBank out n start idx :=
  ⟨(hKeep _ (by decide) (by decide)).trans h.stateCount,(hKeep _ (by decide) (by decide)).trans h.alphabetCount,
    (hKeep _ (by decide) (by decide)).trans h.inputWidth,(hKeep _ (by decide) (by decide)).trans h.startState,
    (hKeep _ (by decide) (by decide)).trans h.zero,(hKeep _ (by decide) (by decide)).trans h.one,
    (hKeep _ (by decide) (by decide)).trans h.outputStates,(hKeep _ (by decide) (by decide)).trans h.outputLabels,
    (hKeep _ (by decide) (by decide)).trans h.outputWidth,(hKeep _ (by decide) (by decide)).trans h.rowStride,
    (hKeep _ (by decide) (by decide)).trans h.transitionCount,(hKeep _ (by decide) (by decide)).trans h.payloadCount,
    (hKeep _ (by decide) (by decide)).trans h.ordinal⟩

set_option maxRecDepth 8000 in
theorem implicit_graph_payload_bit_first {q c N k : ℕ} (M : Program q c) (hq : 0<q)
    (x : Fin N→Bool) (mode : DfaRecord) (idx b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hBank : GraphPayloadBank ws (width q N k) (dagFirst (n:=N) (k:=k) M).val idx)
    (hMeta : ImplicitQueryMetadata ws q N k) (hIn : GraphIndexIn mode (width q N k) idx)
    (hW : graphDfaWidth (width q N k)<ws.length) (hFit : N<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let Q := implicitPhysicalGraphQuery M hq mode
    ∃ u out debit pc, WriterCall (graphOrdinalBitWriterWith mode Q) x (graphOrdinalBitExitWith mode Q)
      (b+1+128*ws.length) debit (alignedAt (graphOrdinalBitWriterWith mode Q).machine.initial 0 (b+1) t)
      (alignedAt pc 0 (b+1) u) [graphDfaDigit (dagEdge M x) (dagLast q N k) idx] ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      GraphPayloadBank out (width q N k) (dagFirst (n:=N) (k:=k) M).val idx ∧ ImplicitQueryMetadata out q N k := by
  let n := width q N k
  let Q := implicitPhysicalGraphQuery M hq mode
  let f := graphIndexFields mode n idx
  let e := dagEdge (k:=k) M x
  let target := dagLast q N k
  let start := dagFirst (n:=N) (k:=k) M
  have hn : 0<n := Nat.zero_lt_of_lt start.isLt
  obtain ⟨hp,ha,hj⟩ := graph_index_bounds mode n idx hn hIn
  let p : Fin (n+1) := ⟨f.1,hp⟩
  let a : Fin n := ⟨f.2.1,ha⟩
  obtain ⟨tA,wA,da,hA,hDataA,hLenA,hLA,hRA,hP,hC,hJ,hKeepA⟩ :=
    graph_decode_first mode x 0 b t ws n idx hn hIn hBank.ordinal hBank.zero hBank.one
      hBank.rowStride hBank.outputWidth hBank.transitionCount hL hRows hR
  have hBankA := hBank.transport (fun k hk => hKeepA k hk.1)
  have hMetaA := hMeta.keep (fun j hj => hKeepA j (metadata_decode j hj))
  obtain ⟨u,out,db,pc,hB,hDataB,hLenB,hLB,hRB,hKeepB⟩ :=
    graph_selected_bit_with_metadata mode e Q x target (physical_graph_query_with_metadata M hq x mode) p a b f.2.2 tA wA
      hBankA.stateCount hBankA.alphabetCount hBankA.inputWidth hP hC hBankA.zero hBankA.one hJ
      (by rw [hLenA]; exact hj.trans hW) (by rwa [hLenA]) hMetaA hLA hDataA (by rwa [hLenA])
  rw [hLenA] at hB hRB
  obtain ⟨_,hSilent⟩ := hA.silent_call
  have hJoin := WriterCall.link (resume:=fun _ => (graphSelectedBitWriterWith mode Q).machine.initial) 0 hSilent hB
  have hResult : (graphCellResult mode e target p a).testBit f.2.2=graphDfaDigit e target idx := by
    cases mode
    · have he : ¬idx<graphDfaCells (width q N k) := Nat.not_lt.mpr hIn.1
      simp only [graphCellResult,graphDfaDigit,if_neg he,f,graphIndexFields]
      have hf := graphFinal_eq target p
      change graphFinal target (idx-graphDfaCells n)=final target p at hf
      rw [hf]
      cases final target p <;> decide
    · change idx<graphDfaCells (width q N k) at hIn
      simp only [graphCellResult,graphDfaDigit,if_pos hIn,graphTransitionBit]
      rw [←graphDest_eq_step e p a]
      rfl
  rw [hResult] at hJoin
  exact ⟨u,out,_,rightPC pc,hJoin,hDataB,hLenB.trans hLenA,hLB,hRB,
    payload_bank_kept_high hBankA hKeepB, hMetaA.keep (fun j hj =>
      hKeepB j (metadata_emit j hj).1 (metadata_emit j hj).2)⟩

theorem graph_after_preserving_first {N : ℕ} (mode : DfaRecord) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (n s idx : ℕ)
    (hBank : GraphPayloadBank ws n s idx) (hIdx : idx<graphLoopStop mode n)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out pc debit,
      WriterCall (graphCycleAfter mode) x (graphCycleAfterExit mode) (b+1+128*ws.length)
        debit (alignedAt (graphCycleAfter mode).machine.initial i (b+1) t) (alignedAt (rightPC pc) i (b+1) u) [] ∧
      graphMoreTag mode pc=decide (idx+1≠graphLoopStop mode n) ∧
      graphDoneTag mode pc=decide (idx+1=graphLoopStop mode n) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      GraphPayloadBank out n s (idx+1) ∧
      ∀ j,j≠fjOutputOrdinal→bankNumbers out j=bankNumbers ws j := by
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
  exact ⟨u,out,pc,_,hAfter,hMore,hDone,hData,hLen,hU,hV,hNext,hKeep⟩

def ImplicitPayloadFrame (q N k b W start idx : ℕ) (t : ℕ→Symbol) : Prop :=
  ∃ ws : List (Row 128), ws.length=W ∧ Rows t (b+1) ws ∧ t b=marker ∧
    t (b+1+128*W)=marker ∧ GraphPayloadBank ws (width q N k) start idx ∧
    ImplicitQueryMetadata ws q N k

theorem ImplicitPayloadFrame.plain {q N k b W start idx : ℕ} {t : ℕ→Symbol}
    (h : ImplicitPayloadFrame q N k b W start idx t) :
    StableGraphFrame b W (width q N k) start idx t := by
  obtain ⟨ws,hW,hRows,hL,hR,hBank,_⟩ := h
  exact ⟨ws,hW,hRows,hL,hR,hBank⟩

def ImplicitPayloadCycle {r q N : ℕ} (W : SourceWriter r 1) (x : Fin N→Bool)
    (again done : Fin r→Bool) (k b w start lo hi : ℕ) (bit : ℕ→Bool) : Prop :=
  ∀ idx t, lo ≤ idx → idx < hi → ImplicitPayloadFrame q N k b w start idx t →
    ∃ u pc debit, WriterCall W x (fun p => again p || done p) (b+1+128*w) debit
      (alignedAt W.machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u) [bit idx] ∧
    again pc=decide (idx+1≠hi) ∧ done pc=decide (idx+1=hi) ∧
      ImplicitPayloadFrame q N k b w start (idx+1) u

set_option maxRecDepth 8000 in
theorem implicit_graph_cycle_first {q c N k : ℕ} (M : Program q c) (hq : 0<q)
    (x : Fin N→Bool) (mode : DfaRecord) (b W : ℕ)
    (hW : graphDfaWidth (width q N k)<W) (hFit : N<2^W) :
    let Q := implicitPhysicalGraphQuery M hq mode
    ImplicitPayloadCycle (q:=q) (graphPayloadCycleWith mode Q) x
      (graphCycleAgainWith mode Q) (graphCycleDoneWith mode Q) k b W
        (dagFirst (n:=N) (k:=k) M).val (graphLoopStart mode (width q N k)) (graphLoopStop mode (width q N k))
        (graphDfaDigit (dagEdge M x) (dagLast q N k)) := by
  let Q := implicitPhysicalGraphQuery M hq mode
  let n := width q N k
  let start := (dagFirst (n:=N) (k:=k) M).val
  dsimp only
  intro idx t hlo hhi hf
  obtain ⟨ws,hLen,hRows,hL,hR,hBank,hMeta⟩ := hf
  subst W
  obtain ⟨v,rows,d,p,hP,hData,hLen,hLeft,hRight,hStage,hMetaStage⟩ :=
    implicit_graph_payload_bit_first M hq x mode idx b t ws hBank hMeta
      ((graph_index_range mode n idx).mpr ⟨hlo,hhi⟩) hW hFit hL hRows hR
  obtain ⟨u,out,s,d',hAfter,hMore,hDone,hData',hLen',hLeft',hRight',hBank',hKeep⟩ :=
    graph_after_preserving_first mode x 0 b v rows n start idx hStage hhi hLeft hData (by rwa [hLen])
  have hCap := congrArg (fun j : ℕ => b+1+128*j) hLen
  have hC := link_aligned_silent (graphOrdinalBitWriterWith mode Q) (graphCycleAfter mode)
    (graphOrdinalBitExitWith mode Q) (graphCycleAfterExit mode)
    x 0 (b+1) t v u p (rightPC s) (graphDfaDigit (dagEdge M x) (dagLast q N k) idx) hCap hP hAfter
  rw [hLen] at hRight'
  have hMeta' := hMetaStage.keep (fun j hj => hKeep j (by
    unfold MetadataColumn at hj
    rcases hj with he|he|he|he <;> subst j <;> decide))
  refine ⟨u,rightPC (rightPC s),d+d'+1,?_,
    (graph_cycle_right_again_with mode Q s).trans hMore,(graph_cycle_right_done_with mode Q s).trans hDone,
    out,hLen'.trans hLen,hData',hLeft',hRight',hBank',hMeta'⟩
  rw [graph_cycle_query_exit_partition]
  exact hC

def ImplicitPayloadStream {r q N : ℕ} (W : SourceWriter r 1) (x : Fin N→Bool)
    (again done : Fin r→Bool) (k b width start hi : ℕ) (bit : ℕ→Bool) (idx count : ℕ) (t : ℕ→Symbol) : Prop :=
  ∃ u pc debit, WriterCall (loopWriter W again) x done (b+1+128*width) debit
    (alignedAt W.machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u)
    (fjPayloadTail bit idx (count+1)) ∧ ImplicitPayloadFrame q N k b width start hi u

theorem implicit_payload_iterate {r q N : ℕ} (W : SourceWriter r 1) (x : Fin N→Bool)
    (again done : Fin r→Bool) (k b w start lo hi : ℕ) (bit : ℕ→Bool)
    (cycle : ImplicitPayloadCycle (q:=q) W x again done k b w start lo hi bit)
    (idx count : ℕ) (t : ℕ→Symbol) (hLo : lo ≤ idx) (hCount : idx+count+1=hi)
    (hFrame : ImplicitPayloadFrame q N k b w start idx t) :
    ImplicitPayloadStream (q:=q) W x again done k b w start hi bit idx count t :=
  ordinal_payload W x again done 0 (b+1) (b+1+128*w) lo hi
    (ImplicitPayloadFrame q N k b w start) bit cycle count idx t hLo hCount hFrame

theorem implicit_graph_payload_stream {q c N k : ℕ} (M : Program q c) (hq : 0<q)
    (x : Fin N→Bool) (mode : DfaRecord) (b W idx count : ℕ) (t : ℕ→Symbol)
    (hW : graphDfaWidth (width q N k)<W) (hFit : N<2^W)
    (hLo : graphLoopStart mode (width q N k) ≤ idx) (hCount : idx+count+1=graphLoopStop mode (width q N k))
    (hFrame : ImplicitPayloadFrame q N k b W (dagFirst (n:=N) (k:=k) M).val idx t) :
    let Q := implicitPhysicalGraphQuery M hq mode
    ImplicitPayloadStream (q:=q) (graphPayloadCycleWith mode Q) x
      (graphCycleAgainWith mode Q) (graphCycleDoneWith mode Q) k b W
      (dagFirst (n:=N) (k:=k) M).val (graphLoopStop mode (width q N k))
      (graphDfaDigit (dagEdge M x) (dagLast q N k)) idx count t :=
  implicit_payload_iterate _ x _ _ k b W _ _ _ _ (implicit_graph_cycle_first M hq x mode b W hW hFit)
    idx count t hLo hCount hFrame

theorem attach_implicit_graph_modes {l r q N k : ℕ} (A : SourceWriter l 1) (B : SourceWriter r 1)
    (againA doneA : Fin l→Bool) (againB doneB : Fin r→Bool)
    (x : Fin N→Bool) (e : Fin (width q N k)→Fin (width q N k)→Bool) (start target : Fin (width q N k))
    (b W mid countA countB : ℕ) (t : ℕ→Symbol)
    (left : ImplicitPayloadStream (q:=q) A x againA doneA k b W start.val mid (graphDfaDigit e target) 0 countA t)
    (right : ∀ u, ImplicitPayloadFrame q N k b W start.val mid u →
      ImplicitPayloadStream (q:=q) B x againB doneB k b W start.val (graphDfaBits (width q N k))
        (graphDfaDigit e target) mid countB u)
    (split : fjPayloadTail (graphDfaDigit e target) 0 (countA+1)++fjPayloadTail (graphDfaDigit e target) mid (countB+1)=
      List.ofFn (fun j : Fin (graphDfaBits (width q N k)) => graphDfaDigit e target j.val)) :
    GraphFooterResult (linkWriter (loopWriter A againA) (loopWriter B againB)
      doneA (fun _ => (loopWriter B againB).machine.initial)) x (secondExit doneB) b W t
      (encodeDfaSource (step e) (live start) (final target)) := by
  obtain ⟨v,p,d,hA,hFrameA⟩ := left
  obtain ⟨u,j,f,hB,hFrameB⟩ := right v hFrameA
  have hAll := link_aligned_words (loopWriter A againA) (loopWriter B againB) doneA doneB
    x 0 (b+1) t v u p j _ _ hA hB
  rw [split] at hAll
  exact attach_graph_footer _ x _ e start target b W (d+f+1) t u _ hAll hFrameB.plain

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
theorem implicit_prepared_graph_writer_first {q c N k : ℕ} (M : Program q c) (hq : 0<q)
    (x : Fin N→Bool) (b W : ℕ) (t : ℕ→Symbol)
    (hW : graphDfaWidth (width q N k)<W) (hFit : N<2^W)
    (hFrame : ImplicitPayloadFrame q N k b W (dagFirst (n:=N) (k:=k) M).val 0 t) :
    let Q := implicitPhysicalGraphQuery M hq
    let e := dagEdge (k:=k) M x
    GraphFooterResult (queryPreparedGraphPayload Q) x (queryPreparedGraphPayloadExit Q) b W t
      (encodeDfaSource (step e) (live (dagFirst M)) (final (dagLast q N k))) := by
  let Q := implicitPhysicalGraphQuery M hq
  let n := width q N k
  let e := dagEdge (k:=k) M x
  let start := dagFirst (n:=N) (k:=k) M
  let target := dagLast q N k
  have hw : 0<graphDfaWidth n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hc : 0<graphDfaCells n := Nat.mul_pos (by omega) (Nat.mul_pos (Nat.zero_lt_of_lt start.isLt) hw)
  have hNum := Nat.sub_add_cancel (show 1≤graphDfaCells n from hc)
  have hPos : 0+(graphDfaCells n-1)+1=graphLoopStop .transition n := by rw [Nat.zero_add,hNum]; rfl
  have hSplit : fjPayloadTail (graphDfaDigit e target) 0 (graphDfaCells n-1+1) ++
      fjPayloadTail (graphDfaDigit e target) (graphDfaCells n) (n+1) =
      (List.ofFn fun j : Fin (graphDfaBits n) => graphDfaDigit e target j.val) := by
    rw [hNum]
    exact graph_dfa_digit_two_pieces e target
  exact attach_implicit_graph_modes (graphPayloadCycleWith .transition (Q .transition))
    (graphPayloadCycleWith .finalFlag (Q .finalFlag)) (graphCycleAgainWith .transition (Q .transition))
    (graphCycleDoneWith .transition (Q .transition)) (graphCycleAgainWith .finalFlag (Q .finalFlag))
    (graphCycleDoneWith .finalFlag (Q .finalFlag)) x e start target b W (graphDfaCells n) (graphDfaCells n-1) n t
    (implicit_graph_payload_stream M hq x .transition b W 0 (graphDfaCells n-1) t hW hFit (Nat.zero_le _) hPos hFrame)
    (fun u hu => implicit_graph_payload_stream M hq x .finalFlag b W (graphDfaCells n) n u hW hFit le_rfl rfl hu)
    hSplit

end P13.Diagnostics.ReachabilityDFA
