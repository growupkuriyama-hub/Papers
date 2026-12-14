import P13.PhysicalCounting.ImplicitGraphDecode
import P13.PhysicalCounting.ReachabilityGraphQueryStream

/-! A final record is a single ordinal comparison. A transition uses
the physical quotient and remainder fields, rejects the wrong clock
layer, accepts a stuttering step, and calls the local step test only
on the remaining branch. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

structure ImplicitBitResult {N : ℕ} (Q : AlignedRoutine) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (f : Bool)
    (K : Fin 128→Prop := GraphCellStable) : Prop where
  trace : ∃ u out d, AlignedRun Q x i (b+1) (b+1+128*ws.length) d t u ∧
    Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
    bankNumbers out fjFinalColumn=(if f then 1 else 0) ∧
    ∀ k,K k → bankNumbers out k=bankNumbers ws k

theorem ImplicitBitResult.weaken {N : ℕ} {Q : AlignedRoutine} {x : Fin N→Bool} {i : Fin (N+2)}
    {b : ℕ} {t : ℕ→Symbol} {ws : List (Row 128)} {f : Bool} {G K : Fin 128→Prop}
    (h : ImplicitBitResult Q x i b t ws f G) (hk : ∀ j,K j→G j) :
    ImplicitBitResult Q x i b t ws f K := by
  obtain ⟨u,out,d,hRun,hRows,hLen,hL,hR,hBit,hKeep⟩ := h.trace
  exact ⟨u,out,d,hRun,hRows,hLen,hL,hR,hBit,fun j hj => hKeep j (hk j hj)⟩

theorem implicit_constant_first {N : ℕ} (f : Bool) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws fjDivOneCol=1)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ImplicitBitResult (constantGraphQuery f) x i b t ws f := by
  let src := if f then fjDivOneCol else initZero
  obtain ⟨u,hRun,hData,hLeft,hRight⟩ := copy_routine_first initZero [(src,fjFinalColumn)] x i b t ws hL hRows hR
  refine ⟨u,runCopies [(src,fjFinalColumn)] ws,_,hRun,hData,runCopies_length _ _,hLeft,hRight,?_,?_⟩
  · rw [bankNumbers,runCopies_column]
    cases f
    · exact h0
    · exact h1
  · intro k hk
    simp only [bankNumbers,runCopies_column,copyOrigin,List.foldl_cons,List.foldl_nil,hk.2.1,if_false]

private theorem select_equality (ws : List (Row 128)) (a b : Fin 128) :
    ([(a,b,true)] : List (RegisterTest 128)).all (registerTest ws) =
      decide (bankNumbers ws a=bankNumbers ws b) := by
  simp [registerTest,bankNumbers]

theorem implicit_guard_first {N : ℕ} {A : Type} {K : Fin 128→Prop} (T : GuardTree 128 A)
    (jobs : A→AlignedRoutine) (f : Bool) (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128))
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker)
    (hJob : ImplicitBitResult (jobs (T.select ws)) x i b t ws f K) :
    ImplicitBitResult (T.calls initZero jobs) x i b t ws f K := by
  obtain ⟨u,out,d,hA,hData,hN,hLeft,hRight,hBit,hKeep⟩ := hJob.trace
  exact ⟨u,out,_,GuardTree.correct_one_trace T initZero jobs (fun _ => d) x i b t u ws hL hRows hR hA,
    hData,hN,hLeft,hRight,hBit,hKeep⟩

def implicitFinalAddress : AlignedRoutine :=
  (copyRoutine initZero [(initN,implicitTargetLayer)]).thenCall
    (alignedSubtract implicitStateCount implicitTargetLayer)

def implicitFinalSelector : GuardTree 128 Bool :=
  .node [(fjReadState,implicitTargetLayer,true)] (.leaf true) (.leaf false)

def implicitFinal : AlignedRoutine :=
  implicitFinalAddress.thenCall (implicitFinalSelector.calls initZero constantGraphQuery)

set_option maxHeartbeats 1000000 in
theorem implicit_final_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (s p : ℕ) (hs : 0<s)
    (hSize : bankNumbers ws implicitStateCount=s) (hN : bankNumbers ws initN=s*s)
    (hP : bankNumbers ws fjReadState=p)
    (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws fjDivOneCol=1)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ImplicitBitResult implicitFinal x i b t ws (decide (p=s*(s-1))) := by
  let cp : List (Fin 128×Fin 128) := [(initN,implicitTargetLayer)]
  obtain ⟨v,hA,hDataA,hLA,hRA⟩ := copy_routine_first initZero cp x i b t ws hL hRows hR
  let a := runCopies cp ws
  have ha : a.length=ws.length := runCopies_length _ _
  have cpAt (k j : Fin 128) (h : copyOrigin cp k=j) :
      bankNumbers a k=bankNumbers ws j :=
    congrArg value ((runCopies_column cp ws k).trans (congrArg (fun r => column r ws) h))
  have haSize := (cpAt implicitStateCount implicitStateCount (by decide)).trans hSize
  have haN := (cpAt implicitTargetLayer initN (by decide)).trans hN
  have hLe : value (column implicitStateCount a)≤value (column implicitTargetLayer a) := by
    change bankNumbers a implicitStateCount≤bankNumbers a implicitTargetLayer
    rw [haSize,haN]
    exact Nat.le_mul_of_pos_left _ hs
  obtain ⟨vB,wB,hB,hDB,hNB,hT,hPresB,hLB,hRB⟩ :=
    aligned_subtract_first implicitStateCount implicitTargetLayer x i b v a hLe hLA hDataA (by rwa [ha])
  have hNB' := hNB.trans ha
  rw [ha] at hB hRB
  have hKeep (k : Fin 128) (hk : GraphCellStable k) : bankNumbers wB k=bankNumbers ws k :=
    (congrArg value (hPresB k hk.1)).trans (cpAt k k (by
      simp only [cp,copyOrigin,List.foldl_cons,List.foldl_nil,hk.1,if_false]))
  have hTarget : bankNumbers wB implicitTargetLayer=s*(s-1) := by
    change bankNumbers wB implicitTargetLayer=bankNumbers a implicitTargetLayer-bankNumbers a implicitStateCount at hT
    simpa only [haN,haSize,Nat.mul_sub_left_distrib,Nat.mul_one] using hT
  have hP' := (hKeep fjReadState (by decide)).trans hP
  let f : Bool := decide (p=s*(s-1))
  have hSelect : implicitFinalSelector.select wB=f := by
    simp only [implicitFinalSelector,GuardTree.select,select_equality,hP',hTarget,f]
    split <;> simp_all
  have hJob : ImplicitBitResult (constantGraphQuery (implicitFinalSelector.select wB)) x i b vB wB f := by
    rw [hSelect]
    exact implicit_constant_first f x i b vB wB ((hKeep initZero (by decide)).trans h0)
      ((hKeep fjDivOneCol (by decide)).trans h1) hLB hDB (by rwa [hNB'])
  obtain ⟨u,out,d,hRun,hData,hLen,hLeft,hRight,hF,hFrame⟩ :=
    (implicit_guard_first implicitFinalSelector constantGraphQuery f x i b vB wB hLB hDB
      (by rwa [hNB']) hJob).trace
  rw [hNB'] at hRun hRight
  exact ⟨u,out,_,(hA.then hB).then hRun,hData,hLen.trans hNB',hLeft,hRight,hF,
    fun k hk => (hFrame k hk).trans (hKeep k hk)⟩

def implicitTransitionSelector : GuardTree 128 (Option Bool) :=
  .node [(implicitTargetLayer,implicitNextLayer,true)]
    (.node [(implicitSourceState,implicitTargetState,true)] (.leaf (some true)) (.leaf none))
    (.leaf (some false))

def implicitTransitionJob (localTest : AlignedRoutine) : Option Bool→AlignedRoutine
  | some f => constantGraphQuery f
  | none => localTest

def implicitTransition (localTest : AlignedRoutine) : AlignedRoutine :=
  implicitDecode.thenCall (implicitTransitionSelector.calls initZero (implicitTransitionJob localTest))

set_option maxHeartbeats 1400000 in
/-- Only a non-idle pair at consecutive layers needs the machine's
local-step operation. This is a physical call interface, not an
assumption of an oracle for the full graph. -/
theorem implicit_transition_first {N : ℕ} {K : Fin 128→Prop} (localTest : AlignedRoutine)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (s p z : ℕ) (edge : Bool) (hs : 0<s) (hp : p<s*s)
    (hCard : bankNumbers ws initN=s*s) (hSize : bankNumbers ws implicitStateCount=s)
    (hP : bankNumbers ws fjReadState=p) (hZ : bankNumbers ws fjReadLetter=z)
    (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws fjDivOneCol=1)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker)
    (hK : ∀ j,K j→GraphCellStable j)
    (hLocal : z/s=p/s+1 → p%s≠z%s → ∀ u out,
      Rows u (b+1) out → u b=marker → u (b+1+128*out.length)=marker →
      bankNumbers out implicitSourceState=p%s → bankNumbers out implicitTargetState=z%s →
      (∀ k,GraphCellStable k → bankNumbers out k=bankNumbers ws k) →
      ImplicitBitResult localTest x i b u out edge K) :
    ImplicitBitResult (implicitTransition localTest) x i b t ws
      (decide (z/s=p/s+1) && (decide (p%s=z%s) || edge)) K := by
  obtain ⟨v,a,d,hDec,hData,hLen,hLeft,hRight,hNext,hTarget,hSrc,hDst,hKeep⟩ :=
    implicit_decode_first x i b t ws s p z hs hp hCard hSize hP hZ h0 h1 hL hRows hR
  have hR' : v (b+1+128*a.length)=marker := by rwa [hLen]
  let f := decide (z/s=p/s+1) && (decide (p%s=z%s) || edge)
  let jobs := implicitTransitionJob localTest
  have hSelect : implicitTransitionSelector.select a =
      if z/s=p/s+1 then if p%s=z%s then some true else none else some false := by
    simp only [implicitTransitionSelector,GuardTree.select,select_equality,hNext,hTarget,hSrc,hDst,
      decide_eq_true_eq]
  have hConst (c : Bool) : ImplicitBitResult (constantGraphQuery c) x i b v a c K :=
    (implicit_constant_first c x i b v a ((hKeep initZero (by decide)).trans h0)
      ((hKeep fjDivOneCol (by decide)).trans h1) hLeft hData hR').weaken hK
  have hJob : ImplicitBitResult (jobs (implicitTransitionSelector.select a)) x i b v a f K := by
    rw [hSelect]
    by_cases ha : z/s=p/s+1
    · by_cases hb : p%s=z%s
      · simpa [f,jobs,implicitTransitionJob,ha,hb] using hConst true
      · simpa [f,jobs,implicitTransitionJob,ha,hb] using hLocal ha hb v a hData hLeft hR' hSrc hDst hKeep
    · simpa [f,jobs,implicitTransitionJob,ha] using hConst false
  obtain ⟨u,out,debit,hRun,hOut,hOutLen,hOutL,hOutR,hF,hFrame⟩ :=
    (implicit_guard_first implicitTransitionSelector jobs f x i b v a hLeft hData hR' hJob).trace
  rw [hLen] at hRun hOutR
  exact ⟨u,out,_,hDec.then hRun,hOut,hOutLen.trans hLen,hOutL,hOutR,hF,
    fun k hk => (hFrame k hk).trans (hKeep k (hK k hk))⟩

/-- Exact final-flag output for the virtual graph, independently of the
original input contents and regardless of the unused target field. -/
theorem implicit_graph_final_first {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool)
    (p z : Fin (width q N k)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hSize : bankNumbers ws implicitStateCount=P11.Complexity.WorkTape.size q N k) (hN : bankNumbers ws initN=width q N k)
    (hP : bankNumbers ws fjReadState=p.val)
    (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws fjDivOneCol=1)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ImplicitBitResult implicitFinal x 0 b t ws (graphRecordBit .finalFlag (dagEdge M x) (dagLast q N k) p z) := by
  rw [dag_final_direct_test]
  exact implicit_final_first x 0 b t ws (P11.Complexity.WorkTape.size q N k) p.val (by unfold P11.Complexity.WorkTape.size; omega) hSize
    (hN.trans (clocked_width_square q N k)) hP h0 h1 hL hRows hR

/-- The output contract for the actual layered configuration graph. The
only remaining branch is the exact local step test, with both operands
already recovered by physical mixed-radix divisions. -/
theorem implicit_graph_transition_first {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool)
    (localTest : AlignedRoutine) (p z : Fin (width q N k)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row 128))
    (hSize : bankNumbers ws implicitStateCount=P11.Complexity.WorkTape.size q N k) (hN : bankNumbers ws initN=width q N k)
    (hP : bankNumbers ws fjReadState=p.val) (hZ : bankNumbers ws fjReadLetter=z.val)
    (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws fjDivOneCol=1)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker)
    (hLocal : stateOf p≠stateOf z → ∀ u out,
      Rows u (b+1) out → u b=marker → u (b+1+128*out.length)=marker →
      bankNumbers out implicitSourceState=(stateOf p).val →
      bankNumbers out implicitTargetState=(stateOf z).val →
      (∀ k,GraphCellStable k → bankNumbers out k=bankNumbers ws k) →
      ImplicitBitResult localTest x 0 b u out (packedArcBit M x (stateOf p) (stateOf z))) :
    ImplicitBitResult (implicitTransition localTest) x 0 b t ws
      (graphRecordBit .transition (dagEdge M x) (dagLast q N k) p z) := by
  rw [dag_transition_single_observation]
  simp only [localArc_exact,Fin.ext_iff,graph_state_nat]
  have hp := p.isLt.trans_le (le_of_eq (clocked_width_square q N k))
  refine implicit_transition_first localTest x 0 b t ws (P11.Complexity.WorkTape.size q N k) p.val z.val
    (packedArcBit M x (stateOf p) (stateOf z)) (by unfold P11.Complexity.WorkTape.size; omega) hp
    (hN.trans (clocked_width_square q N k)) hSize hP hZ h0 h1 hL hRows hR (fun _ h => h) ?_
  intro _ hn u out hData hLeft hRight hSrc hDst hFrame
  exact hLocal (fun h => hn (congrArg Fin.val h)) u out hData hLeft hRight hSrc hDst hFrame

end P13.Diagnostics.ReachabilityDFA
