import P13.PhysicalCounting.ReachabilityGraphIteration

/-! An arbitrary protected graph-record reader can be plugged into the
verified physical loop. Only that reader must know whether the graph
is literal or implicit; ordinal decoding, output, and loop control
are the same actual machines in both cases. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker)
open DiagnosticColumns

def graphPayloadCycleWith (mode : DfaRecord) (Q : AlignedRoutine) :=
  linkWriter (graphOrdinalBitWriterWith mode Q) (graphCycleAfter mode)
    (graphOrdinalBitExitWith mode Q) (fun _ => (graphCycleAfter mode).machine.initial)
def graphCycleAgainWith (mode : DfaRecord) (Q : AlignedRoutine) :
    Fin (virtualControls (graphPayloadCycleWith mode Q).machine)→Bool :=
  secondExit (secondExit (graphMoreTag mode))
def graphCycleDoneWith (mode : DfaRecord) (Q : AlignedRoutine) :
    Fin (virtualControls (graphPayloadCycleWith mode Q).machine)→Bool :=
  secondExit (secondExit (graphDoneTag mode))
def graphPayloadLoopWith (mode : DfaRecord) (Q : AlignedRoutine) := loopWriter (graphPayloadCycleWith mode Q) (graphCycleAgainWith mode Q)

private theorem second_exit_or {q r : ℕ} (f g : Fin r→Bool) (p : Fin (q+r)) :
    (secondExit f p || secondExit g p) = secondExit (fun j => f j || g j) p := by
  unfold secondExit
  cases finSumFinEquiv.symm p <;> rfl

theorem graph_cycle_query_exit_partition (mode : DfaRecord) (Q : AlignedRoutine) :
    (fun p => graphCycleAgainWith mode Q p || graphCycleDoneWith mode Q p) = secondExit (graphCycleAfterExit mode) := by
  have hLeaf : (fun p => graphMoreTag mode p || graphDoneTag mode p)=(graphCycleTest mode).stop := by
    funext p
    unfold graphMoreTag graphDoneTag
    cases (graphCycleTest mode).stop p <;> cases guardTag (graphCycleGuard mode) p <;> rfl
  funext p
  change (secondExit (secondExit (graphMoreTag mode)) p || secondExit (secondExit (graphDoneTag mode)) p)=
    secondExit (secondExit (graphCycleTest mode).stop) p
  rw [second_exit_or]
  have hM : (fun k : Fin (virtualControls (graphCycleAfter mode).machine) =>
      secondExit (graphMoreTag mode) k || secondExit (graphDoneTag mode) k)=
      secondExit (graphCycleTest mode).stop := by
    funext k
    rw [second_exit_or,hLeaf]
  exact congrArg (fun g : Fin (virtualControls (graphCycleAfter mode).machine)→Bool =>
    secondExit (q:=virtualControls (graphOrdinalBitWriterWith mode Q).machine) g p) hM

theorem graph_cycle_right_again_with (mode : DfaRecord) (Q : AlignedRoutine)
    (p : Fin (graphCycleTest mode).control) :
    graphCycleAgainWith mode Q (rightPC (rightPC p)) = graphMoreTag mode p :=
  (second_exit_at_right _ (rightPC p)).trans (second_exit_at_right _ p)

theorem graph_cycle_right_done_with (mode : DfaRecord) (Q : AlignedRoutine)
    (p : Fin (graphCycleTest mode).control) :
    graphCycleDoneWith mode Q (rightPC (rightPC p)) = graphDoneTag mode p :=
  (second_exit_at_right _ (rightPC p)).trans (second_exit_at_right _ p)

theorem graph_payload_cycle_from_query {N n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (Q : AlignedRoutine) (x : Fin N→Bool) (start target : Fin n)
    (query : GraphQueryContract Q x mode e target) (idx b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hBank : GraphPayloadBank ws n start.val idx) (hIn : GraphIndexIn mode n idx)
    (hW : graphDfaWidth n<ws.length) (hFit : N<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit pc, WriterCall (graphPayloadCycleWith mode Q) x
        (fun k => graphCycleAgainWith mode Q k || graphCycleDoneWith mode Q k) (b+1+128*ws.length)
        debit (alignedAt (graphPayloadCycleWith mode Q).machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u)
        [graphDfaDigit e target idx] ∧
      graphCycleAgainWith mode Q pc=decide (idx+1≠graphLoopStop mode n) ∧
      graphCycleDoneWith mode Q pc=decide (idx+1=graphLoopStop mode n) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      GraphPayloadBank out n start.val (idx+1) := by
  obtain ⟨v,rows,d,p,hP,hData,hLen,hLeft,hRight,hStage⟩ :=
    graph_payload_bit_from_query mode e Q x start target query idx b t ws hBank hIn hW hFit hL hRows hR
  have hIn' := ((graph_index_range mode n idx).mp hIn).2
  have hRight' := congrArg (fun k : ℕ => v (b+1+128*k)) hLen
  have hRight'' := hRight'.trans hRight
  obtain ⟨u,out,s,d',hA,hMore,hDone,hData',hLen',hLeft',hRight',hBank'⟩ :=
    graph_after_first mode x 0 b v rows n start.val idx hStage hIn' hLeft hData hRight''
  have hCap := congrArg (fun k : ℕ => b+1+128*k) hLen
  have hC := link_aligned_silent (graphOrdinalBitWriterWith mode Q) (graphCycleAfter mode)
    (graphOrdinalBitExitWith mode Q) (graphCycleAfterExit mode)
    x 0 (b+1) t v u p (rightPC s) (graphDfaDigit e target idx) hCap hP hA
  refine ⟨u,out,d+d'+1,rightPC (rightPC s),?_,(graph_cycle_right_again_with mode Q s).trans hMore,
    (graph_cycle_right_done_with mode Q s).trans hDone,hData',hLen'.trans hLen,hLeft',?_,hBank'⟩
  · rw [graph_cycle_query_exit_partition mode Q]
    exact hC
  · exact (congrArg u hCap).symm.trans hRight'

set_option maxRecDepth 8000 in
theorem query_graph_cycle_contract {N n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (Q : AlignedRoutine) (x : Fin N→Bool) (start target : Fin n)
    (query : GraphQueryContract Q x mode e target) (b width : ℕ)
    (hW : graphDfaWidth n<width) (hFit : N<2^width) :
    GraphStreamCycle (graphPayloadCycleWith mode Q) x
      (graphCycleAgainWith mode Q) (graphCycleDoneWith mode Q) b width n start.val
      (graphLoopStart mode n) (graphLoopStop mode n) (graphDfaDigit e target) := by
  intro idx t hlo hhi hFrame
  obtain ⟨ws,hLen,hRows,hL,hR,hBank⟩ := hFrame
  subst width
  obtain ⟨u,ys,debit,pc,hCall,hAgain,hDone,hData,hLen',hLeft,hRight,hBank'⟩ :=
    graph_payload_cycle_from_query mode e Q x start target query idx b t ws hBank
      ((graph_index_range mode n idx).mpr ⟨hlo,hhi⟩) hW hFit hL hRows hR
  exact ⟨u,pc,debit,hCall,hAgain,hDone,ys,hLen',hData,hLeft,hRight,hBank'⟩

set_option maxRecDepth 8000 in
theorem query_graph_stream_contract {N n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (Q : AlignedRoutine) (x : Fin N→Bool) (start target : Fin n)
    (query : GraphQueryContract Q x mode e target) (b width idx count : ℕ) (t : ℕ→Symbol)
    (hLo : graphLoopStart mode n ≤ idx) (hCount : idx+count+1=graphLoopStop mode n)
    (hW : graphDfaWidth n<width) (hFit : N<2^width)
    (hFrame : StableGraphFrame b width n start.val idx t) :
    GraphStreamResult (graphPayloadCycleWith mode Q) x
      (graphCycleAgainWith mode Q) (graphCycleDoneWith mode Q) b width n start.val
      (graphLoopStop mode n) (graphDfaDigit e target) idx count t :=
  graph_stream_cycle_iterate (graphPayloadCycleWith mode Q) x
    (graphCycleAgainWith mode Q) (graphCycleDoneWith mode Q) b width n start.val
    (graphLoopStart mode n) (graphLoopStop mode n) (graphDfaDigit e target)
    (query_graph_cycle_contract mode e Q x start target query b width hW hFit)
    idx count t hLo hCount hFrame

theorem graph_query_loop_specializes (mode : DfaRecord) :
    graphPayloadLoopWith mode (graphQuery mode)=graphPayloadLoop mode := rfl

def queryPreparedGraphPayload (Q : DfaRecord→AlignedRoutine) := linkWriter (graphPayloadLoopWith .transition (Q .transition)) (graphPayloadLoopWith .finalFlag (Q .finalFlag))
  (graphCycleDoneWith .transition (Q .transition)) (fun _ => (graphPayloadLoopWith .finalFlag (Q .finalFlag)).machine.initial)
def queryPreparedGraphPayloadExit (Q : DfaRecord→AlignedRoutine) :
    Fin (virtualControls (queryPreparedGraphPayload Q).machine)→Bool := secondExit (graphCycleDoneWith .finalFlag (Q .finalFlag))

def JoinedGraphStreamResult {q r N : ℕ} (A : SourceWriter q 1) (B : SourceWriter r 1)
    (x : Fin N→Bool) (doneA : Fin q→Bool) (doneB : Fin r→Bool)
    (b width n start last : ℕ) (t : ℕ→Symbol) (word : List Bool) : Prop :=
  let W := linkWriter A B doneA (fun _ => B.machine.initial)
  ∃ u debit pc, WriterCall W x (secondExit doneB) (b+1+128*width) debit
    (alignedAt W.machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u) word ∧
    StableGraphFrame b width n start last u

theorem join_graph_mode_streams {q r N : ℕ} (A : SourceWriter q 1) (B : SourceWriter r 1)
    (x : Fin N→Bool) (againA doneA : Fin q→Bool) (againB doneB : Fin r→Bool)
    (b width n start mid last countA countB : ℕ) (t : ℕ→Symbol) (bit : ℕ→Bool)
    (word : List Bool) (split : fjPayloadTail bit 0 (countA+1)++fjPayloadTail bit mid (countB+1)=word)
    (left : GraphStreamResult A x againA doneA b width n start mid bit 0 countA t)
    (right : ∀ v, StableGraphFrame b width n start mid v →
      GraphStreamResult B x againB doneB b width n start last bit mid countB v) :
    JoinedGraphStreamResult (loopWriter A againA) (loopWriter B againB) x doneA doneB
      b width n start last t word := by
  obtain ⟨v,p,a,hA,hFrameA⟩ := left
  obtain ⟨u,s,d,hB,hFrameB⟩ := right v hFrameA
  have hAll := link_aligned_words (loopWriter A againA) (loopWriter B againB)
    doneA doneB x 0 (b+1) t v u p s _ _ hA hB
  rw [split] at hAll
  exact ⟨u,a+d+1,rightPC s,hAll,hFrameB⟩

set_option maxRecDepth 8000 in
theorem query_prepared_graph_payload_contract {N n : ℕ} (e : Fin n→Fin n→Bool)
    (Q : DfaRecord→AlignedRoutine) (x : Fin N→Bool) (start target : Fin n)
    (query : ∀ mode, GraphQueryContract (Q mode) x mode e target)
    (b width : ℕ) (t : ℕ→Symbol)
    (hW : graphDfaWidth n<width) (hFit : N<2^width)
    (hFrame : StableGraphFrame b width n start.val 0 t) :
    JoinedGraphStreamResult (graphPayloadLoopWith .transition (Q .transition))
      (graphPayloadLoopWith .finalFlag (Q .finalFlag)) x
      (graphCycleDoneWith .transition (Q .transition)) (graphCycleDoneWith .finalFlag (Q .finalFlag))
      b width n start.val (graphDfaBits n) t
      (List.ofFn fun j : Fin (graphDfaBits n) => graphDfaDigit e target j.val) := by
  have hw : 0<graphDfaWidth n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hc : 0<graphDfaCells n :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.zero_lt_of_lt start.isLt) hw)
  have hNum := Nat.sub_add_cancel (show 1≤graphDfaCells n from hc)
  have hPos : 0+(graphDfaCells n-1)+1=graphLoopStop .transition n := by
    rw [Nat.zero_add,hNum]
    rfl
  have hSplit : fjPayloadTail (graphDfaDigit e target) 0 (graphDfaCells n-1+1) ++
      fjPayloadTail (graphDfaDigit e target) (graphDfaCells n) (n+1) =
      (List.ofFn fun j : Fin (graphDfaBits n) => graphDfaDigit e target j.val) := by
    rw [hNum]
    exact graph_dfa_digit_two_pieces e target
  exact join_graph_mode_streams (graphPayloadCycleWith .transition (Q .transition))
    (graphPayloadCycleWith .finalFlag (Q .finalFlag)) x
    (graphCycleAgainWith .transition (Q .transition)) (graphCycleDoneWith .transition (Q .transition))
    (graphCycleAgainWith .finalFlag (Q .finalFlag)) (graphCycleDoneWith .finalFlag (Q .finalFlag))
    b width n start.val (graphDfaCells n) (graphDfaBits n) (graphDfaCells n-1) n
    t (graphDfaDigit e target) _ hSplit
    (query_graph_stream_contract .transition e (Q .transition) x start target (query .transition) b width
      0 (graphDfaCells n-1) t (Nat.zero_le _) hPos hW hFit hFrame)
    (fun v hv => query_graph_stream_contract .finalFlag e (Q .finalFlag) x start target
      (query .finalFlag) b width (graphDfaCells n) n v le_rfl rfl hW hFit hv)

theorem query_prepared_graph_specializes :
    queryPreparedGraphPayload graphQuery=preparedGraphPayload := rfl


/-- A real input-independent reader can use the same physical
controller. Its only modified column is the returned Boolean. -/
def constantGraphQuery (bit : Bool) :=
  copyRoutine initZero [(if bit then fjDivOneCol else initZero,fjFinalColumn)]

theorem constant_graph_query_contract {N n : ℕ} (x : Fin N→Bool)
    (mode : DfaRecord) (e : Fin n→Fin n→Bool) (target : Fin n) (bit : Bool)
    (hBit : ∀ p a, graphRecordBit mode e target p a=bit) :
    GraphQueryContract (constantGraphQuery bit) x mode e target := by
  intro p a b t ws hN hM hW hRow hCol hZ hOne hFit hL hRows hR
  let src := if bit then fjDivOneCol else initZero
  obtain ⟨u,hRun,hData,hLeft,hRight⟩ :=
    copy_routine_first initZero [(src,fjFinalColumn)] x 0 b t ws hL hRows hR
  refine ⟨u,runCopies [(src,fjFinalColumn)] ws,_,hRun,hData,runCopies_length _ _,hLeft,hRight,?_,?_⟩
  · rw [hBit,bankNumbers,runCopies_column]
    cases bit
    · exact hZ
    · exact hOne
  · intro k hk
    simp only [bankNumbers,runCopies_column,copyOrigin,List.foldl_cons,List.foldl_nil,
      hk.2.1,if_false]

/-- A singleton graph with no edges needs no encoded graph tape at all.
The input-independent readers are available on an arbitrary raw tape,
including the empty tape. -/
theorem singleton_graph_query_contract {N : ℕ} (x : Fin N→Bool) (mode : DfaRecord) :
    GraphQueryContract (constantGraphQuery (match mode with | .transition => false | .finalFlag => true))
      x mode (fun (_ _ : Fin 1) => false) (0 : Fin 1) := by
  apply constant_graph_query_contract
  intro p a
  cases mode
  · simp only [graphRecordBit]
    have h : p=(0 : Fin 1) := Subsingleton.elim _ _
    simp only [h,decide_true]
  · rfl

end P13.Diagnostics.ReachabilityDFA
