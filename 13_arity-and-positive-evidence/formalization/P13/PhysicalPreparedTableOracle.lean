import P13.PhysicalPreparedQuery

/-! One leaf of the physical edge oracle. It copies its arguments
from protected caller registers, invokes a table query, and writes an
actual answer bit. The source and target fields need not occupy the
scratch layout used by the arithmetic implementation. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

structure TableQueryLayout (C : ℕ) where
  e : Fin CellWorkSize↪Fin C
  zero : Fin C
  stride : Fin C
  count : Fin C
  left : Fin C
  bitWidth : Fin C
  one : Fin C
  right : Fin C
  goalL : Fin C
  goalR : Fin C
  output : Fin C

def TableQueryLayout.sources {C : ℕ} (P : TableQueryLayout C) : List (Fin C) :=
  [P.zero,P.stride,P.count,P.left,P.bitWidth,P.one,P.right,P.goalL,P.goalR]

def TableQueryLayout.plan {C : ℕ} (P : TableQueryLayout C) : List (Fin C×Fin C) :=
  parameterCopies P.e P.zero P.stride P.count P.left P.bitWidth P.one P.right

inductive QueryMode (m : ℕ)
  | one (a : Fin m)
  | all

def QueryMode.count {m : ℕ} : QueryMode m→ℕ
  | .one a => a.val
  | .all => m

def QueryMode.answer {n m : ℕ} (d : Fin n→Fin m→Fin n) (p q u v : Fin n) :
    QueryMode m→Bool
  | .one a => decide (pairStep d (p,q) a=(u,v))
  | .all => seek (fun a => decide (pairStep d (p,q) a=(u,v))) m

def QueryMode.debit {m : ℕ} (C rows n w p q : ℕ) : QueryMode m→ℕ
  | .one a => letterCallDebit C rows n m w p q a.val
  | .all => scanCallDebit C rows n m w

def preparedTableOracle {C : ℕ} (P : TableQueryLayout C) (scan : Bool) : AlignedRoutine :=
  (copyRoutine P.zero P.plan).thenCall (if scan then
    scanOracle P.e P.left P.goalL P.goalR P.zero P.one P.output
    else letterOracle P.e P.goalL P.goalR P.zero P.one P.output)

def TableQueryLayout.hasInput {C n m : ℕ} (P : TableQueryLayout C) (mode : QueryMode m) (w : ℕ)
    (p q U V : Fin n) (ws : List (Row C)) : Prop :=
  value (column P.zero ws)=0 ∧ value (column P.stride ws)=m*w ∧
  value (column P.count ws)=mode.count ∧ value (column P.left ws)=p.val ∧
  value (column P.bitWidth ws)=w ∧ value (column P.one ws)=1 ∧
  value (column P.right ws)=q.val ∧ value (column P.goalL ws)=U.val ∧
  value (column P.goalR ws)=V.val

theorem prepared_prefix_table_oracle {C inputN n m w : ℕ} (P : TableQueryLayout C)
    (hProtect : ∀ k∈P.sources,k∉Set.range P.e)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin inputN→Bool) (table : DensePrefix x w d) (p q U V : Fin n) (mode : QueryMode m)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (hWpos : 0<w)
    (hData : P.hasInput mode w p q U V ws)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let scan := match mode with | .all => true | .one _ => false
    ∃ u out, AlignedRun (preparedTableOracle P scan) x 0 (b+1) (b+1+C*ws.length)
      (P.plan.length*(4*(C*ws.length)+3)+1+mode.debit C ws.length n w p.val q.val) t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column P.output out)=(if mode.answer d p q U V then 1 else 0) ∧
      (∀ k,k∉Set.range P.e → k≠P.output → column k out=column k ws) ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker := by
  let mid := runCopies P.plan ws
  have hZero := hProtect P.zero (by simp [TableQueryLayout.sources])
  have hStride := hProtect P.stride (by simp [TableQueryLayout.sources])
  have hCount := hProtect P.count (by simp [TableQueryLayout.sources])
  have hLeft := hProtect P.left (by simp [TableQueryLayout.sources])
  have hWidth := hProtect P.bitWidth (by simp [TableQueryLayout.sources])
  have hOne := hProtect P.one (by simp [TableQueryLayout.sources])
  have hRight := hProtect P.right (by simp [TableQueryLayout.sources])
  have hGL := hProtect P.goalL (by simp [TableQueryLayout.sources])
  have hGR := hProtect P.goalR (by simp [TableQueryLayout.sources])
  have ⟨hCopy,hKeep⟩ := parameter_copy_exact P.e P.zero P.stride P.count P.left P.bitWidth P.one
    P.right ws hZero hStride hCount hLeft hWidth hOne hRight
  have hc (a k : Fin C) (hk : (a,k)∈P.plan) : value (column k mid)=value (column a ws) :=
    congrArg value (hCopy _ hk)
  rcases hData with ⟨hz,hs,hc',hp,hwidth,ho,hq,hu,hv⟩
  have hz' := (hc P.zero (P.e 0) (by simp [TableQueryLayout.plan,parameterCopies])).trans hz
  have hs' := (hc P.stride (P.e 5) (by simp [TableQueryLayout.plan,parameterCopies])).trans hs
  have hf' := (hc P.count (P.e 9) (by simp [TableQueryLayout.plan,parameterCopies])).trans hc'
  have hp' := (hc P.left (P.e 10) (by simp [TableQueryLayout.plan,parameterCopies])).trans hp
  have hw' := (hc P.bitWidth (P.e 11) (by simp [TableQueryLayout.plan,parameterCopies])).trans hwidth
  have ho' := (hc P.one (P.e 12) (by simp [TableQueryLayout.plan,parameterCopies])).trans ho
  have hq' := (hc P.right (P.e 13) (by simp [TableQueryLayout.plan,parameterCopies])).trans hq
  have hP := (congrArg value (hKeep P.left hLeft)).trans hp
  have hU := (congrArg value (hKeep P.goalL hGL)).trans hu
  have hV := (congrArg value (hKeep P.goalR hGR)).trans hv
  have hZ := (congrArg value (hKeep P.zero hZero)).trans hz
  have hO := (congrArg value (hKeep P.one hOne)).trans ho
  obtain ⟨s,hCopyRun,hMid,hL,hR⟩ := copy_routine_first P.zero P.plan x 0 b t ws hl hw hr
  have hLen : mid.length=ws.length := runCopies_length _ _
  have hR' : s (b+1+C*mid.length)=marker := by rw [hLen]; exact hR
  cases mode with
  | one a =>
    obtain ⟨u,out,hRun,hOut,hN,hVal,hFrame,hLu,hRu⟩ :=
      letter_oracle_prefix_first P.e P.goalL P.goalR P.zero P.one P.output hGL hGR hZero hOne h d x table p q U V a
        b s mid hWpos hz' hf' hp' hw' ho' hq' hs' hU hV hZ hO
        (hLen.symm ▸ hFit) (hLen.symm ▸ hCap) hL hMid hR'
    rw [hLen] at hRun hN hRu
    refine ⟨u,out,hCopyRun.then hRun,hOut,hN,?_,?_,hLu,hRu⟩
    · simpa only [QueryMode.answer,decide_eq_true_eq] using hVal
    · exact fun k hk ho => (hFrame k hk ho).trans (hKeep k hk)
  | all =>
    obtain ⟨u,out,hRun,hOut,hN,hVal,hFrame,hLu,hRu⟩ :=
      scan_oracle_prefix_first P.e P.left P.goalL P.goalR P.zero P.one P.output hLeft hGL hGR hZero hOne
        h d x table p q U V b s mid hWpos hz' hf' hP hw' ho' hq' hs' hU hV hZ hO
        (hLen.symm ▸ hFit) (hLen.symm ▸ hCap) hL hMid hR'
    rw [hLen] at hRun hN hRu
    exact ⟨u,out,hCopyRun.then hRun,hOut,hN,hVal,
      (fun k hk ho => (hFrame k hk ho).trans (hKeep k hk)),hLu,hRu⟩

theorem prepared_table_oracle {C n m w : ℕ} (P : TableQueryLayout C)
    (hProtect : ∀ k∈P.sources,k∉Set.range P.e)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (p q U V : Fin n) (mode : QueryMode m)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (hWpos : 0<w)
    (hData : P.hasInput mode w p q U V ws)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let scan := match mode with | .all => true | .one _ => false
    ∃ u out, AlignedRun (preparedTableOracle P scan) (raw h d) 0 (b+1) (b+1+C*ws.length)
      (P.plan.length*(4*(C*ws.length)+3)+1+mode.debit C ws.length n w p.val q.val) t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column P.output out)=(if mode.answer d p q U V then 1 else 0) ∧
      (∀ k,k∉Set.range P.e → k≠P.output → column k out=column k ws) ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker := by
  exact prepared_prefix_table_oracle P hProtect h d (raw h d) (raw_dense_prefix h d) p q U V mode b t ws hWpos hData hFit hCap hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
